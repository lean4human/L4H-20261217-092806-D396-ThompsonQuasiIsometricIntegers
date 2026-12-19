import WordMetrics

open scoped Finset

namespace ThompsonIntegerRank

variable {G : Type} [Group G]

theorem word_ball_finite {d : G → G → ℕ} (hd : wordMetricFor G d) (n : ℕ) :
    Set.Finite {x : G | d 1 x ≤ n} := by
  classical
  obtain ⟨S, finiteS, words⟩ := hd
  let alphabet := S ∪ Inv.inv '' S
  have : Finite alphabet := (finiteS.union (finiteS.image Inv.inv)).to_subtype
  let products (p : Σ i : Fin (n + 1), Fin i.val → alphabet) : G :=
    (List.ofFn fun j => (p.2 j).val).prod
  apply (Set.finite_range products).subset
  intro x hx
  obtain ⟨w, hw, value, allowed⟩ := (words 1 x n).mp hx
  have signed (i : Fin w.length) : w.get i ∈ alphabet := by
    rcases allowed (w.get i) (List.get_mem _ _) with left | right
    · exact Or.inl left
    · exact Or.inr ⟨(w.get i)⁻¹, right, inv_inv _⟩
  refine ⟨⟨⟨w.length, by omega⟩, fun i => ⟨w.get i, signed i⟩⟩, ?_⟩
  simpa [products] using value

end ThompsonIntegerRank
