-- Prove2me | Theorems.hex_01.hex_46.Thm_SYK_CLT_centeredGaussianSquares_sum_memLp_four
-- name    : SYK.CLT.centeredGaussianSquares_sum_memLp_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:11:27.005073+00:00
-- url     : https://prove2.me/theorems/0146fe3d-fd59-59bf-a414-d2a3e7dd799c
-- title:
--   CLT: centered Gaussian Squares sum mem Lp four
-- statement:
--   The CLT construction uses the centered Gaussian Squares sum mem Lp four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L138-L144
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L138-L144

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_02.hex_55.Def_SYK_Probability_GaussianChaos_CoefficientIBP
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.centeredGaussianSquares_sum_memLp_four {ι : Type*} [Fintype ι] :
    MemLp (fun g : ι → ℝ => ∑ i : ι, centeredGaussianSquare (g i)) 4
      (gaussianCouplings ι) := by sorry
