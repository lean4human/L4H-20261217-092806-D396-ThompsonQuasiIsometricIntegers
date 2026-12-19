import Target
import Mathlib

theorem wordMetricFor_self_zero {G : Type} [Group G] {d : G → G → ℕ}
    (h : wordMetricFor G d) (x : G) : d x x = 0 := by
  obtain ⟨S, _, words⟩ := h
  exact Nat.le_zero.mp ((words x x 0).mpr ⟨[], by simp, by simp, by simp⟩)

theorem wordMetricFor_triangle_nat {G : Type} [Group G] {d : G → G → ℕ}
    (h : wordMetricFor G d) (x y z : G) : d x z ≤ d x y + d y z := by
  obtain ⟨S, _, words⟩ := h
  obtain ⟨u, hlenU, hprodU, hlettersU⟩ := (words x y _).mp le_rfl
  obtain ⟨v, hlenV, hprodV, hlettersV⟩ := (words y z _).mp le_rfl
  apply (words x z _).mpr
  refine ⟨u ++ v, by simpa only [List.length_append] using Nat.add_le_add hlenU hlenV,
    ?_, ?_⟩
  · rw [List.prod_append, hprodU, hprodV]
    group
  · intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hlettersU a ha
    · exact hlettersV a ha

private theorem wordMetricFor_reverse_le {G : Type} [Group G] {d : G → G → ℕ}
    (metric : wordMetricFor G d) (x y : G) : d y x ≤ d x y := by
  obtain ⟨S,_,words⟩ := metric
  obtain ⟨w,length,product,letters⟩ := (words x y _).mp le_rfl
  refine (words y x _).mpr ⟨(w.map fun g => g⁻¹).reverse, by simpa using length,?_,?_⟩
  · rw [← List.prod_inv_reverse, product, mul_inv_rev, inv_inv]
  · intro g mem
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp mem)
    simpa only [inv_inv] using (letters z hz).symm

theorem wordMetricFor_symmetric {G : Type} [Group G] {d : G → G → ℕ}
    (metric : wordMetricFor G d) (x y : G) : d x y = d y x :=
  le_antisymm (wordMetricFor_reverse_le metric y x) (wordMetricFor_reverse_le metric x y)
