-- Prove2me | Theorems.hex_1e.hex_0b.Thm_AvramDividend_Classical_continuousQuadraticVariation_add_finiteVariation_stochlean
-- name    : AvramDividend.Classical.continuousQuadraticVariation_add_finiteVariation_stochlean
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:42:46.811074+00:00
-- url     : https://prove2.me/theorems/1e0bcc3b-048a-55b4-b213-a0c8d19e0cb7
-- title:
--   Continuous quadratic variation is unchanged by a finite-variation semimartingale perturbation
-- statement:
--   The continuous bracket of the sum of two semimartingales is the sum of their continuous brackets plus twice their continuous covariation. A finite-variation semimartingale has vanishing continuous bracket and is quadratic pure jump in StochLean's sense. Its continuous covariation with any semimartingale vanishes; symmetry handles the order of the summands. Intersect the full-measure events for these identities and simplify for every time. This supplies the bracket invariance needed to remove the finite-variation dividend strategy and initial capital from the controlled reserve.
-- source:
--   StochLean continuous bracket addition d026124b-30ca-5206-81c0-864526b80bcb; covariation symmetry 9d3be8fb-aadf-49c7-82c5-13b2514864c2; quadratic pure-jump covariation 1370ee2d-f87f-4b9b-b906-7d6c1b26522b.

import Definitions.hex_68.hex_da.Def_StochLean_Probability_Process_Semimartingale_QuadraticCovariation_ContinuousPart_F000
open MeasureTheory ProbabilityTheory
open scoped NNReal

theorem AvramDividend.Classical.continuousQuadraticVariation_add_finiteVariation_stochlean
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale X F P) (hY : IsSemimartingale Y F P)
    (hSum : IsSemimartingale (X + Y) F P)
    (hF : F.IsUsual P) (hv : HasFiniteVariationPaths Y P) :
    Indistinguishable (hSum.continuousQuadraticVariation hF)
      (hX.continuousQuadraticVariation hF) P := by sorry
