-- Prove2me | solution 1 for MetricTSPSublinear.lemma_5_5_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:37.565123+00:00
-- url     : https://prove2.me/submissions/da81bedc-07de-4fa4-866d-d358ecf0c80d

import Mathlib

theorem solution (M K KS D εM wTS wB0 wB wT0 wT1 wT1S wTstarS wTstar : ℝ)
    (hD : D = M - K)
    (h43 : M - 2 * D ≤ wT0)
    (h52 : wT0 - wT1 ≤ 2 * D + εM)
    (hB0 : wB0 ≤ wTS - KS)
    (h44 : wTS - KS ≤ 2 * D)
    (hB : wB ≤ wB0 + (M - wT1))
    (hshort : wT1 - wTstar = wT1S - wTstarS)
    (hT1S : wT1S ≤ wTS)
    (hstarS : wTstarS = KS - wB) :
    wT1 ≥ K - 3 * D - εM ∧ wB ≤ 6 * D + εM ∧ wT1 - wTstar ≤ 8 * D + εM ∧
      wTstar ≥ K - 11 * D - 2 * εM := by
  subst hD
  have h1 : wT1 ≥ K - 3 * (M - K) - εM := by linarith
  have h2 : wB ≤ 6 * (M - K) + εM := by linarith
  have h3 : wT1 - wTstar ≤ 8 * (M - K) + εM := by rw [hshort, hstarS]; linarith
  exact ⟨h1, h2, h3, by linarith⟩
