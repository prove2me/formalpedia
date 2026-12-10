-- Prove2me | solution 1 for NeighbourlySimplicesUniqueness.k8_r_le_2_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:37:27.265499+00:00
-- url     : https://prove2.me/submissions/9acbe2db-dff5-4d83-93f7-a9d3ba19ae95

theorem solution (r r2 : Nat) (hr : r ≥ 1) (hr2 : r2 + 1 ≤ r)
    (hfin : 190 * (78 * r - 46 * r2) ≤ 190 * 128 + 156) :
    (r = 1 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 0) ∨ (r = 2 ∧ r2 = 1) := by
  by_cases h1 : r = 1
  · exact Or.inl ⟨h1, by omega⟩
  · by_cases h2 : r2 = 0
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
