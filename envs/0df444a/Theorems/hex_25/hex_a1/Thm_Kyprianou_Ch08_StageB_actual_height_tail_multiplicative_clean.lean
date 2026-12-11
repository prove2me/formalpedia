-- Prove2me | Theorems.hex_25.hex_a1.Thm_Kyprianou_Ch08_StageB_actual_height_tail_multiplicative_clean
-- name    : Kyprianou.Ch08.StageB.actual_height_tail_multiplicative_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:54:09.259488+00:00
-- url     : https://prove2.me/theorems/25a18448-e05f-5b65-b789-67052a0b08c8
-- title:
--   Kyprianou.Ch08.StageB.actual_height_tail_multiplicative (clean re-publication)
-- statement:
--   Under the exact hypotheses of Theorem 8.2, the no-drawdown survival functional satisfies the exponential identity S(a,h) = exp(-a * F(h)) where F(h) = -log S(1,h). This is the strong-Markov mathematical core of the actual-height law, reducing the level-a integral to the unit-level tail.
-- source:
--   Source-faithful decomposition child of Kyprianou Chapter 8 Theorem 8.2 actual-height law (parent 3eded364-8075-43f9-bae4-12db613bec33): isolates the multiplicative/strong-Markov identity (gap hmult) with the exact original-path event and payoff from Definitions.Def_Kyprianou_Ch08_StageCFoundation_D. -- clean re-publication of Kyprianou.Ch08.StageB.actual_height_tail_multiplicative (original proof by WillR, submission 3f77babf-813f-47ef-9f56-937c3ebf2945); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.actual_height_tail_multiplicative_clean
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W)
    (q : ℝ) (hq : 0 ≤ q) :
    ∀ a h : ℝ, 0 < a → 0 < h →
      (∫ ω in {ω | NoDrawdownBeforeUpcrossing D.X a h ω}, Real.exp (Phi ψ q * a) * discountedAt q (tauPlus D.X a ω) ∂P) =
      Real.exp (-a * (-Real.log (∫ ω in {ω | NoDrawdownBeforeUpcrossing D.X 1 h ω}, Real.exp (Phi ψ q * 1) * discountedAt q (tauPlus D.X 1 ω) ∂P))) := by
  sorry
