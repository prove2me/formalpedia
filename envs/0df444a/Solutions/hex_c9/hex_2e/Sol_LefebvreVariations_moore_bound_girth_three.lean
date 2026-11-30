-- Prove2me | solution 1 for LefebvreVariations.moore_bound_girth_three
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:58:02.691158+00:00
-- url     : https://prove2.me/submissions/339511fd-f581-48fe-b9be-47299e1ef465

import Mathlib


theorem solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (hD : DecidableRel G.Adj),
      (∀ v : Fin n, G.degree v = k) ∧
      G.girth = 3 ∧
      n ≤ 1 + k * ∑ i ∈ Finset.range ((3 - 1) / 2), (k - 1) ^ i := by
  refine ⟨k + 1, ⊤, inferInstance, fun v => ?_, ?_, ?_⟩
  · simp
  · apply SimpleGraph.girth_top
    simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast (by omega : 3 ≤ k + 1)
  · simp
