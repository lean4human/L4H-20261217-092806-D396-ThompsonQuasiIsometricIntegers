import FiniteWordBalls

namespace ThompsonIntegerRank

variable {G : Type} [Group G]

/-- The sum of the metric on the group and the lattice's usual integer-coordinate distances. -/
def sumDistance {n : ℕ} (d : G → G → ℕ) (x y : G × (Fin n → ℤ)) : ℕ :=
  d x.1 y.1 + ∑ i, (x.2 i - y.2 i).natAbs

private theorem sumDistance_triangle {n : ℕ} {d : G → G → ℕ} (hd : wordMetricFor G d)
    (x y z : G × (Fin n → ℤ)) :
    sumDistance d x z ≤ sumDistance d x y + sumDistance d y z := by
  have lattice : (∑ i, (x.2 i - z.2 i).natAbs) ≤
      (∑ i, (x.2 i - y.2 i).natAbs) + (∑ i, (y.2 i - z.2 i).natAbs) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [show x.2 i - z.2 i = (x.2 i - y.2 i) + (y.2 i - z.2 i) by ring]
    exact Int.natAbs_add_le _ _
  unfold sumDistance
  have base := wordMetricFor_triangle_nat hd x.1 y.1 z.1
  omega

private theorem sumDistance_symmetric {n : ℕ} {d : G → G → ℕ} (hd : wordMetricFor G d)
    (x y : G × (Fin n → ℤ)) : sumDistance d x y = sumDistance d y x := by
  unfold sumDistance
  rw [wordMetricFor_symmetric hd x.1 y.1]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.natAbs_neg (x.2 i - y.2 i), neg_sub]

private def axisPoint {n : ℕ} (base : G × (Fin n → ℤ)) (radius : ℕ) (i : Fin n) :
    G × (Fin n → ℤ) :=
  (base.1, fun coord => base.2 coord + if coord = i then (radius : ℤ) else 0)

private theorem axisPoint_radius {n : ℕ} {d : G → G → ℕ} (hd : wordMetricFor G d)
    (base : G × (Fin n → ℤ)) (radius : ℕ) (i : Fin n) :
    sumDistance d base (axisPoint base radius i) = radius := by
  unfold sumDistance
  simp only [axisPoint, wordMetricFor_self_zero hd, sub_add_cancel_left, Int.natAbs_neg, zero_add]
  simp [apply_ite Int.natAbs]

private theorem axisPoint_separation {n : ℕ} {d : G → G → ℕ} (hd : wordMetricFor G d)
    (base : G × (Fin n → ℤ)) (radius : ℕ) {i j : Fin n} (distinct : i ≠ j) :
    sumDistance d (axisPoint base radius i) (axisPoint base radius j) = 2 * radius := by
  unfold sumDistance
  simp only [axisPoint, wordMetricFor_self_zero hd, add_sub_add_left_eq_sub, zero_add]
  calc
    (∑ k : Fin n, ((if k = i then (radius : ℤ) else 0) -
        (if k = j then (radius : ℤ) else 0)).natAbs) =
      ∑ k : Fin n, ((if k = i then radius else 0) + (if k = j then radius else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases ki : k = i
        · subst k
          simp [distinct]
        · by_cases kj : k = j
          · simp [kj, distinct.symm]
          · simp [ki, kj]
    _ = 2 * radius := by simp [Finset.sum_add_distrib, two_mul]

/-- Coarse density and the lower distortion inequality bound the lattice rank by one source ball. -/
theorem rank_le_ball_size {n : ℕ} {d : G → G → ℕ} (hd : wordMetricFor G d)
    (f : G → G × (Fin n → ℤ)) (A B : ℕ)
    (lower : ∀ x y : G, d x y ≤ A * sumDistance d (f x) (f y) + B)
    (onto : ∀ y, ∃ x, sumDistance d (f x) y ≤ B) :
    n ≤ Nat.card {x : G // d 1 x ≤ A * (2 * B + 1) + B} := by
  classical
  let points (i : Fin n) := axisPoint (f 1) (B + 1) i
  choose preimage close using fun i => onto (points i)
  have radius (i : Fin n) : d 1 (preimage i) ≤ A * (2 * B + 1) + B := by
    have triangle := sumDistance_triangle hd (f 1) (points i) (f (preimage i))
    rw [sumDistance_symmetric hd (points i) (f (preimage i))] at triangle
    have distance : sumDistance d (f 1) (f (preimage i)) ≤ 2 * B + 1 := by
      have axis := axisPoint_radius hd (f 1) (B + 1) i
      change sumDistance d (f 1) (points i) = B + 1 at axis
      have nearby := close i
      omega
    exact (lower 1 (preimage i)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ distance) _)
  let encode (i : Fin n) : {x : G // d 1 x ≤ A * (2 * B + 1) + B} :=
    ⟨preimage i, radius i⟩
  have injective : Function.Injective encode := by
    intro i j eq
    by_contra distinct
    have same : preimage i = preimage j := congrArg Subtype.val eq
    have around := sumDistance_triangle hd (points i) (f (preimage i)) (points j)
    rw [sumDistance_symmetric hd (points i) (f (preimage i))] at around
    have separation := axisPoint_separation hd (f 1) (B + 1) distinct
    have first := close i
    have second := close j
    change sumDistance d (points i) (points j) = 2 * (B + 1) at separation
    rw [same] at first around
    omega
  have : Finite {x : G // d 1 x ≤ A * (2 * B + 1) + B} :=
    (word_ball_finite hd _).to_subtype
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective encode injective

/-- Any family reaching arbitrarily high lattice rank needs varying distortion or density bounds. -/
theorem no_uniform_bounds_in_all_lattice_ranks {d : G → G → ℕ} (hd : wordMetricFor G d)
    (A B : ℕ)
    (assumed : ∀ n, ∃ f : G → G × (Fin n → ℤ),
      (∀ x y, d x y ≤ A * sumDistance d (f x) (f y) + B) ∧
      ∀ y, ∃ x, sumDistance d (f x) y ≤ B) : False := by
  let size := Nat.card {x : G // d 1 x ≤ A * (2 * B + 1) + B}
  obtain ⟨f, lower, onto⟩ := assumed (size + 1)
  have bound : size + 1 ≤ size := rank_le_ball_size hd f A B lower onto
  omega

end ThompsonIntegerRank

#print axioms ThompsonIntegerRank.rank_le_ball_size
#print axioms ThompsonIntegerRank.no_uniform_bounds_in_all_lattice_ranks
