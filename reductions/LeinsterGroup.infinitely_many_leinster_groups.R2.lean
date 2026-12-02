import FormalConjectures.Wikipedia.LeinsterGroup

/-! A cyclic group of prime order acted on by inversion supplies a nonabelian
route to unbounded orders. The two primes are explicit functions of u and v.
The group family occurs in De Medts and Maróti, *Perfect numbers and finite
groups*, Corollary 5.9 (doi:10.4171/RSMUP/129-2). Taking a power of two as the
initial integer in the recursion in Joris Nieuwveld's *A note on Leinster groups*
gives the prime candidates used here. -/
namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2

/-- The arithmetic question is whether these two numbers are simultaneously
prime for unbounded u + v. -/
def H1 : Prop := ∀ n : ℕ, ∃ u v x y : ℕ, n ≤ 2^(u+v+1) ∧
  x.Prime ∧ y.Prime ∧ y+1 = 2^(u+v+1) + 2^(u+1) ∧ x+1 = 2^(v+1)*y

/-- Realize every qualifying pair by a finite group of the specified order. -/
def H2 : Prop := ∀ u v x y : ℕ, x.Prime → y.Prime →
  y+1 = 2^(u+v+1) + 2^(u+1) → x+1 = 2^(v+1)*y →
  ∃ (G : Type) (_ : Group G) (_ : Fintype G),
    LeinsterGroup.IsLeinster G ∧ Fintype.card G = y*(2^(u+v+1)*x)

theorem main : H1 → H2 → type_of% @LeinsterGroup.infinitely_many_leinster_groups := by
  rintro h1 h2 ⟨n, bound⟩
  obtain ⟨u, v, x, y, hn, hx, hy, hey, hex⟩ := h1 n
  obtain ⟨G, gG, fG, hg, hc⟩ := h2 u v x y hx hy hey hex
  have hlt := bound G gG fG hg
  rw [hc] at hlt
  have hmul := Nat.le_mul_of_pos_right (2^(u+v+1)) hx.pos
  have hmul' := Nat.le_mul_of_pos_left (2^(u+v+1)*x) hy.pos
  omega

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2
