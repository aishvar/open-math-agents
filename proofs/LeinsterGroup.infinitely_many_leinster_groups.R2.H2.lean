import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R2

/-! Normal subgroups of a coprime semidirect product with abelian factors. -/

noncomputable section

namespace LeinsterNormalPairs

open SemidirectProduct

variable {A C : Type*} [CommGroup A] [CommGroup C] {φ : C →* MulAut A}

/-- The two coordinates of any element of a normal subgroup belong to it separately. -/
theorem normal_mem_iff (cop : (Nat.card A).Coprime (Nat.card C))
    (N : Subgroup (A ⋊[φ] C)) [N.Normal] (a : A) (c : C) :
    (⟨a, c⟩ : A ⋊[φ] C) ∈ N ↔ inl a ∈ N ∧ inr c ∈ N := by
  rw [mk_eq_inl_mul_inr]
  refine ⟨fun h => ?_, fun h => N.mul_mem h.1 h.2⟩
  let q := QuotientGroup.mk' N
  have he : q (inl a) * q (inr c) = 1 := by
    rw [← map_mul]
    exact (QuotientGroup.eq_one_iff _).2 h
  have he' : q (inl a) = (q (inr c))⁻¹ := eq_inv_of_mul_eq_one_left he
  have hl : orderOf (q (inl a)) ∣ Nat.card A :=
    (orderOf_map_dvd (q.comp inl) a).trans (orderOf_dvd_natCard a)
  have hr : orderOf (q (inr c)) ∣ Nat.card C :=
    (orderOf_map_dvd (q.comp inr) c).trans (orderOf_dvd_natCard c)
  have hd : orderOf (q (inl a)) ∣ Nat.card C := by simpa only [he', orderOf_inv] using hr
  have ha := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes cop hl hd)
  have hc : q (inr c) = 1 := by simpa only [ha, one_mul] using he
  exact ⟨(QuotientGroup.eq_one_iff _).1 ha, (QuotientGroup.eq_one_iff _).1 hc⟩

/-- The kernel coordinate is invariant and the complement coordinate acts trivially modulo it. -/
structure NormalPair (φ : C →* MulAut A) where
  kernelPart : Subgroup A
  complementPart : Subgroup C
  invariant : ∀ c a, a ∈ kernelPart → φ c a ∈ kernelPart
  trivialMod : ∀ c ∈ complementPart, ∀ a, φ c a * a⁻¹ ∈ kernelPart

local instance {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

namespace NormalPair

theorem ext {P Q : NormalPair φ} (hu : P.kernelPart = Q.kernelPart)
    (hk : P.complementPart = Q.complementPart) : P = Q := by
  cases P; cases Q; congr

variable (P : NormalPair φ)

def subgroup : Subgroup (A ⋊[φ] C) where
  carrier := {g | g.left ∈ P.kernelPart ∧ g.right ∈ P.complementPart}
  one_mem' := ⟨P.kernelPart.one_mem, P.complementPart.one_mem⟩
  mul_mem' hx hy := ⟨P.kernelPart.mul_mem hx.1 (P.invariant _ _ hy.1),
    P.complementPart.mul_mem hx.2 hy.2⟩
  inv_mem' hx := ⟨P.invariant _ _ (P.kernelPart.inv_mem hx.1), P.complementPart.inv_mem hx.2⟩

instance : P.subgroup.Normal where
  conj_mem n hn g := by
    change n.left ∈ P.kernelPart ∧ n.right ∈ P.complementPart at hn
    change (g * n * g⁻¹).left ∈ P.kernelPart ∧ (g * n * g⁻¹).right ∈ P.complementPart
    constructor
    · have h := P.kernelPart.mul_mem (P.invariant g.right n.left hn.1)
          (P.trivialMod n.right hn.2 g.left⁻¹)
      have hc : (g.right * n.right) * g.right⁻¹ = n.right := by simp [mul_comm, mul_assoc]
      have res : φ (g.right * n.right) (φ g.right⁻¹ g.left⁻¹) = φ n.right g.left⁻¹ := by
        rw [← MulAut.mul_apply, ← map_mul, hc]
      simp only [mul_left, mul_right, inv_left, res]
      simpa only [inv_inv, mul_comm, mul_assoc, mul_left_comm] using h
    · simpa [mul_comm, mul_assoc, mul_left_comm] using hn.2

/-- Recover the admissible pair from a normal subgroup. -/
def ofNormal (N : Subgroup (A ⋊[φ] C)) [hN : N.Normal] : NormalPair φ where
  kernelPart := N.comap inl
  complementPart := N.comap inr
  invariant c a h := by
    change inl (φ c a) ∈ N
    rw [inl_aut]
    simpa using hN.conj_mem (inl a) h (inr c)
  trivialMod c hc a := by
    change inl (φ c a * a⁻¹) ∈ N
    change inr c ∈ N at hc
    have h := N.mul_mem hc (hN.conj_mem (inr c⁻¹) (by simpa using N.inv_mem hc) (inl a))
    simpa [map_mul, inl_aut, mul_assoc] using h

/-- An equivalence of types, sufficient to transfer any sum over normal subgroups. -/
def equiv (cop : (Nat.card A).Coprime (Nat.card C)) :
    NormalPair φ ≃ {N : Subgroup (A ⋊[φ] C) // N.Normal} where
  toFun P := ⟨P.subgroup, inferInstance⟩
  invFun N := @ofNormal _ _ _ _ _ N.1 N.2
  left_inv P := by
    apply NormalPair.ext
    · ext a
      change (a ∈ P.kernelPart ∧ 1 ∈ P.complementPart) ↔ _
      simp
    · ext c
      change (1 ∈ P.kernelPart ∧ c ∈ P.complementPart) ↔ _
      simp
  right_inv N := by
    let _ := N.2
    apply Subtype.ext
    ext x
    exact (normal_mem_iff cop N.1 x.left x.right).symm

def equivProd : P.subgroup ≃ P.kernelPart × P.complementPart where
  toFun x := (⟨x.1.left, x.2.1⟩, ⟨x.1.right, x.2.2⟩)
  invFun x := ⟨⟨x.1.1, x.2.1⟩, x.1.2, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite A] [Finite C] : Finite (NormalPair φ) :=
  Finite.of_injective (fun P : NormalPair φ => (P.kernelPart, P.complementPart))
    (fun _ _ h => NormalPair.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

end NormalPair

local instance [Finite A] [Finite C] : Finite (A ⋊[φ] C) :=
  Finite.of_equiv (A × C) SemidirectProduct.equivProd.symm

open scoped Classical
local instance [Finite A] [Finite C] : Fintype (NormalPair φ) := Fintype.ofFinite _
local instance [Finite A] [Finite C] :
    Fintype {N : Subgroup (A ⋊[φ] C) // N.Normal} := Fintype.ofFinite _

/-- The normal subgroup order sum as an explicit sum over compatible pairs. -/
theorem sum_normal_orders [Fintype A] [Fintype C] (cop : (Nat.card A).Coprime (Nat.card C)) :
    ∑ N : {N : Subgroup (A ⋊[φ] C) // N.Normal}, Nat.card N =
      ∑ P : NormalPair φ, Nat.card P.kernelPart * Nat.card P.complementPart := by
  classical
  apply Eq.symm
  apply Fintype.sum_equiv (NormalPair.equiv cop)
  intro P
  change _ = Nat.card P.subgroup
  rw [Nat.card_congr P.equivProd, Nat.card_prod]

end LeinsterNormalPairs

end

/-! Normal subgroup orders for a prime-order kernel and an abelian complement. -/

noncomputable section
open scoped Classical
open LeinsterNormalPairs

namespace LeinsterPrimeKernel

variable {A C : Type*} [CommGroup A] [CommGroup C] {φ : C →* MulAut A}

private def fullPair (φ : C →* MulAut A) (K : Subgroup C) : NormalPair φ where
  kernelPart := ⊤
  complementPart := K
  invariant := by simp
  trivialMod := by simp

private def emptyPair (φ : C →* MulAut A) (K : Subgroup φ.ker) : NormalPair φ where
  kernelPart := ⊥
  complementPart := K.map φ.ker.subtype
  invariant := by simp
  trivialMod := by
    rintro c ⟨k, _, rfl⟩ a
    have hk : φ k.1 = 1 := k.2
    simp [hk]

private theorem le_ker_of_bot (P : NormalPair φ) (h : P.kernelPart = ⊥) :
    P.complementPart ≤ φ.ker := by
  intro k hk
  change φ k = 1
  ext a
  simpa [h, mul_inv_eq_one] using P.trivialMod k hk a

private def pairEquiv (φ : C →* MulAut A) [Finite A] [hp : Fact (Nat.card A).Prime] :
    Subgroup C ⊕ Subgroup φ.ker ≃ NormalPair φ := by
  haveI : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp hp.out.one_lt
  let f : Subgroup C ⊕ Subgroup φ.ker → NormalPair φ := Sum.elim (fullPair φ) (emptyPair φ)
  apply Equiv.ofBijective f
  constructor
  · intro x y he
    cases x with
    | inl x => cases y with
      | inl y => exact congrArg Sum.inl (congrArg NormalPair.complementPart he)
      | inr y => exact (top_ne_bot (congrArg NormalPair.kernelPart he)).elim
    | inr x => cases y with
      | inl y => exact (bot_ne_top (congrArg NormalPair.kernelPart he)).elim
      | inr y =>
        apply congrArg Sum.inr
        exact Subgroup.map_injective φ.ker.subtype_injective (congrArg NormalPair.complementPart he)
  · intro P
    rcases P.kernelPart.eq_bot_or_eq_top_of_prime_card with he | he
    · refine ⟨Sum.inr (P.complementPart.subgroupOf φ.ker), NormalPair.ext he.symm ?_⟩
      exact Subgroup.map_subgroupOf_eq_of_le (le_ker_of_bot P he)
    · exact ⟨Sum.inl P.complementPart, NormalPair.ext he.symm rfl⟩

local instance {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

local instance {G : Type*} [Group G] [Finite G] : Fintype (Subgroup G) := Fintype.ofFinite _
local instance [Finite A] [Finite C] : Finite (A ⋊[φ] C) :=
  Finite.of_equiv (A × C) SemidirectProduct.equivProd.symm
local instance [Finite A] [Finite C] : Fintype {N : Subgroup (A ⋊[φ] C) // N.Normal} := Fintype.ofFinite _
local instance [Finite A] [Finite C] : Fintype (NormalPair φ) := Fintype.ofFinite _

theorem sum_prime_kernel [Fintype A] [Fintype C] [Fact (Nat.card A).Prime]
    (cop : (Nat.card A).Coprime (Nat.card C)) :
    ∑ N : {N : Subgroup (A ⋊[φ] C) // N.Normal}, Nat.card N =
      Nat.card A * (∑ K : Subgroup C, Nat.card K) + ∑ K : Subgroup φ.ker, Nat.card K := by
  rw [sum_normal_orders (φ := φ) cop]
  let e := pairEquiv φ
  rw [← e.sum_comp (fun P => Nat.card P.kernelPart * Nat.card P.complementPart), Fintype.sum_sum_type]
  have he (K : Subgroup φ.ker) : Nat.card (K.map φ.ker.subtype) = Nat.card K :=
    (Nat.card_congr (Subgroup.equivMapOfInjective K φ.ker.subtype φ.ker.subtype_injective).toEquiv).symm
  change (∑ K : Subgroup C, Nat.card (⊤ : Subgroup A) * Nat.card K) +
    (∑ K : Subgroup φ.ker, Nat.card (⊥ : Subgroup A) * Nat.card (K.map φ.ker.subtype)) = _
  simp only [Subgroup.card_top, Subgroup.card_bot, he, one_mul, Finset.mul_sum]

end LeinsterPrimeKernel

end

namespace LeinsterInversion
open Multiplicative
abbrev Cyc (n : ℕ) := Multiplicative (ZMod n)

private def flip (A : Type*) [CommGroup A] : Cyc 2 →* MulAut A where
  toFun k := if k.toAdd = 0 then 1 else MulEquiv.inv A
  map_one' := by change (if (0 : ZMod 2) = 0 then _ else _) = _; simp
  map_mul' k l := by
    change (if k.toAdd + l.toAdd = 0 then _ else _) = _
    have binary (z : ZMod 2) : z = 0 ∨ z = 1 := by fin_cases z <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases binary k.toAdd with hk | hk <;>
      rcases binary l.toAdd with hl | hl <;>
      ext a <;> simp [hk, hl, show (1 : ZMod 2) + 1 = 0 by decide]

private def parity (m : ℕ) : Cyc (2*m) →* Cyc 2 :=
  (ZMod.castHom (dvd_mul_right 2 m) (ZMod 2)).toAddMonoidHom.toMultiplicative

def action (p m : ℕ) : Cyc (2*m) →* MulAut (Cyc p) := (flip (Cyc p)).comp (parity m)

private theorem card_cyc (n : ℕ) : Nat.card (Cyc n) = n := by
  change Nat.card (ZMod n) = _
  exact Nat.card_zmod n

theorem card_ker (p m : ℕ) (hp : 2 < p) : Nat.card (action p m).ker = m := by
  have hne : (MulEquiv.inv (Cyc p) : MulAut (Cyc p)) ≠ 1 := by
    intro h
    have he := DFunLike.congr_fun h (ofAdd (1 : ZMod p))
    change -(1 : ZMod p) = 1 at he
    have htwo : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
           _ = 1 + (-1) := by rw [he]
           _ = 0 := by simp
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) hd
  have hk : (action p m).ker = (parity m).ker := by
    ext k
    change (if ((parity m) k).toAdd = 0 then 1 else MulEquiv.inv (Cyc p)) = 1 ↔ (parity m) k = 1
    by_cases h : ((parity m) k).toAdd = 0
    · change _ ↔ ((parity m) k).toAdd = 0
      simp [h]
    · change _ ↔ ((parity m) k).toAdd = 0
      simp [h, hne]
  rw [hk]
  have hs : Function.Surjective (parity m) := ZMod.castHom_surjective (dvd_mul_right 2 m)
  have he := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective (parity m) hs).toEquiv
  have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup (parity m).ker
  rw [he, card_cyc, card_cyc] at hh
  omega

end LeinsterInversion

/-! A conditional source of Leinster groups from two explicit primes. -/
noncomputable section
open scoped Classical
namespace LeinsterInversion

local instance {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
local instance {G : Type*} [Group G] [Finite G] : Fintype (Subgroup G) := Fintype.ofFinite _
local instance {G : Type*} [Group G] [Finite G] : Fintype {N : Subgroup G // N.Normal} := Fintype.ofFinite _

-- The cyclic subgroup correspondence also appears in the project's dihedral proof by TheWaler.
private theorem cyclic_sum (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] :
    (∑ H : Subgroup G, Nat.card H) = ∑ d ∈ (Nat.card G).divisors, d := by
  have hker (H : Subgroup G) : H = (powMonoidHom (α := G) (Nat.card H)).ker := by
    apply Subgroup.eq_of_le_of_card_ge
    · intro x hx
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : H)))
    · rw [IsCyclic.card_powMonoidHom_ker, Nat.gcd_eq_right (Subgroup.card_subgroup_dvd_card H)]
  refine Finset.sum_bij (fun H _ => Nat.card H) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro H _
    exact Nat.mem_divisors.mpr ⟨H.card_subgroup_dvd_card, Nat.card_pos.ne'⟩
  · intro H _ K _ h
    rw [hker H, hker K, h]
  · intro d hd
    refine ⟨(powMonoidHom (α := G) d).ker, Finset.mem_univ _, ?_⟩
    exact (IsCyclic.card_powMonoidHom_ker G d).trans (Nat.gcd_eq_right (Nat.mem_divisors.mp hd).1)

abbrev group (y m : ℕ) := Cyc y ⋊[action y m] Cyc (2*m)

instance (y m : ℕ) [NeZero y] [NeZero m] : Fintype (group y m) :=
  Fintype.ofEquiv (Cyc y × Cyc (2*m)) SemidirectProduct.equivProd.symm

theorem group_card (y m : ℕ) [NeZero y] [NeZero m] : Fintype.card (group y m) = y * (2*m) := by
  rw [← Nat.card_eq_fintype_card, SemidirectProduct.card]
  change Nat.card (ZMod y) * Nat.card (ZMod (2*m)) = _
  rw [Nat.card_zmod, Nat.card_zmod]

theorem group_sum (y m : ℕ) [NeZero y] [NeZero m] (hy : y.Prime) (hy2 : 2 < y)
    (cop : y.Coprime (2*m)) :
    (∑ H : {H : Subgroup (group y m) // H.Normal}, Nat.card H) =
      y * (∑ d ∈ (2*m).divisors, d) + ∑ d ∈ m.divisors, d := by
  have hcy (n : ℕ) : Nat.card (Cyc n) = n := Nat.card_zmod n
  have : Fact (Nat.card (Cyc y)).Prime := ⟨by rwa [hcy]⟩
  have hh := LeinsterPrimeKernel.sum_prime_kernel (φ := action y m)
     (by simpa only [hcy] using cop)
  let _ : Fintype (action y m).ker := Fintype.ofFinite _
  rw [cyclic_sum, cyclic_sum, hcy, hcy, card_ker y m hy2] at hh
  exact hh

private theorem divisors_two_pow_mul_prime (n x : ℕ) (hx : x.Prime) (hx2 : 2 < x) :
    (∑ d ∈ (2^n * x).divisors, d) = (2^(n+1)-1)*(x+1) := by
  have hc : Nat.Coprime 2 x := (Nat.coprime_primes Nat.prime_two hx).mpr (by omega)
  rw [(hc.pow_left n).sum_divisors_mul, ← ArithmeticFunction.sigma_one_apply,
    ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, hx.divisors]
  have hsum (k : ℕ) : (∑ i ∈ Finset.range k, 2^i) + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h := hsum (n+1)
  have ho : 1 ≠ x := by omega
  rw [show (∑ i ∈ Finset.range (n+1), 2^i) = 2^(n+1)-1 by omega]
  simp [ho, Nat.add_comm]

/-- `u` and `v` are arbitrary natural numbers for which both displayed numbers are prime. -/
theorem pair_witness (u v x y : ℕ) (hx : x.Prime) (hy : y.Prime)
    (hey : y + 1 = 2^(u+v+1) + 2^(u+1)) (hex : x + 1 = 2^(v+1)*y) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G),
      (∑ H : {H : Subgroup G // H.Normal}, Nat.card H) = 2 * Fintype.card G ∧
      Fintype.card G = y * (2^(u+v+1)*x) := by
  have hz : 0 < 2^(u+v) := by positivity
  have hu : 0 < 2^u := by positivity
  have hv : 0 < 2^v := by positivity
  have hy2 : 2 < y := by rw [pow_succ, pow_succ] at hey; omega
  have hxy : y < x := by rw [pow_succ] at hex; nlinarith
  have hc : y.Coprime (2^(u+v+1)*x) :=
    ((Nat.coprime_primes hy Nat.prime_two).mpr (by omega)).pow_right _ |>.mul_right
      ((Nat.coprime_primes hy hx).mpr (by omega))
  let m := 2^(u+v)*x
  have : NeZero m := ⟨Nat.mul_ne_zero (by positivity) hx.ne_zero⟩
  have : NeZero y := ⟨hy.ne_zero⟩
  have hm : 2*m = 2^(u+v+1)*x := by dsimp [m]; ring
  refine ⟨group y m, inferInstance, inferInstance, ?_, by rw [group_card, hm]⟩
  rw [group_sum y m hy hy2 (by rwa [hm]), group_card, hm,
    divisors_two_pow_mul_prime _ x hx (by omega)]
  dsimp only [m]
  rw [divisors_two_pow_mul_prime _ x hx (by omega)]
  have h1 : 0 < 2^(u+v+1) := by positivity
  have h2 : 0 < 2^(u+v+1+1) := by positivity
  zify [h1, h2] at hey hex ⊢
  simp only [pow_add, pow_one] at hey hex ⊢
  linear_combination (2 * (2:ℤ)^u * 2^v - 1 - y) * hex - (2:ℤ)^v * 2 * y * hey

end LeinsterInversion

end

theorem OMA.solution : OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2.H2 := by
  intro u v x y hx hy hey hex
  obtain ⟨G, gG, fG, hs, hc⟩ := LeinsterInversion.pair_witness u v x y hx hy hey hex
  refine ⟨G, gG, fG, ?_, hc⟩
  unfold LeinsterGroup.IsLeinster
  convert hs using 2 <;> first | apply Subsingleton.elim | ext k <;> simp
