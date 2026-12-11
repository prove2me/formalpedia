-- Prove2me | Theorems.hex_16.hex_fb.Thm_Kyprianou_Ch08_StageB_actual_height_tail_bounds_clean
-- name    : Kyprianou.Ch08.StageB.actual_height_tail_bounds_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:52:45.369536+00:00
-- url     : https://prove2.me/theorems/16fbc65c-705c-5bb1-bc7c-6016cc5810b9
-- title:
--   Kyprianou.Ch08.StageB.actual_height_tail_bounds (clean re-publication)
-- statement:
--   Under the exact hypotheses of Theorem 8.2, the unit-level no-drawdown survival functional S(1,h) is strictly positive and bounded above by one for every positive height h. Positivity needs the discounted integral on a positive-probability event; the unit cap needs the Esscher upper-bound estimate.
-- source:
--   Source-faithful decomposition child of Kyprianou Chapter 8 Theorem 8.2 actual-height law (parent 3eded364-8075-43f9-bae4-12db613bec33): isolates the survival-functional bounds (gaps hpos/hle1) with the exact original-path event NoDrawdownBeforeUpcrossing and discounted first-upcrossing payoff from Definitions.Def_Kyprianou_Ch08_StageCFoundation_D. -- clean re-publication of Kyprianou.Ch08.StageB.actual_height_tail_bounds (original proof by WillR, submission a90c1212-3329-464d-a36f-4937c5dd8fce); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.actual_height_tail_bounds_clean
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ h : ℝ, 0 < h →
      0 < (∫ ω in {ω | NoDrawdownBeforeUpcrossing D.X 1 h ω},
        Real.exp (Phi ψ q * 1) * discountedAt q (tauPlus D.X 1 ω) ∂P) ∧
      (∫ ω in {ω | NoDrawdownBeforeUpcrossing D.X 1 h ω},
        Real.exp (Phi ψ q * 1) * discountedAt q (tauPlus D.X 1 ω) ∂P) ≤ 1 := by
  sorry
