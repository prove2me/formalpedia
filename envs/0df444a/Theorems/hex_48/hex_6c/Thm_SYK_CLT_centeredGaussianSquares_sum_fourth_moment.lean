-- Prove2me | Theorems.hex_48.hex_6c.Thm_SYK_CLT_centeredGaussianSquares_sum_fourth_moment
-- name    : SYK.CLT.centeredGaussianSquares_sum_fourth_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:23.287215+00:00
-- url     : https://prove2.me/theorems/486cd77f-d537-5ba7-b443-372d0a8e9370
-- title:
--   CLT: centered Gaussian Squares sum fourth moment
-- statement:
--   Exact fourth moment of the unnormalized independent Gaussian-square sum.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/IndependentFourthMoment.lean#L154-L160
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/IndependentFourthMoment.lean#L154-L160

module
public import Definitions.hex_12.hex_3d.Def_SYK_CLT_Quadratic_GaussianQuadraticObservable
public import Mathlib.Algebra.Order.Star.Real
public import Definitions.hex_fc.hex_c4.Def_SYK_CLT_Quadratic_GaussianFourthMoment
public import Definitions.hex_34.hex_03.Def_SYK_Probability_IndependentMoments
public import Definitions.hex_e8.hex_b9.Def_SYK_CLT_Quadratic_IndependentFourthMoment
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK.GaussianChaos
open SYK SYK.CLT
variable {ι : Type*} [Fintype ι]

theorem SYK.CLT.centeredGaussianSquares_sum_fourth_moment :
    (∫ g : ι → ℝ,
      (∑ i : ι, centeredGaussianSquare (g i)) ^ 4
      ∂gaussianCouplings ι) =
      3 * (Fintype.card ι : ℝ) ^ 2 + 12 * (Fintype.card ι : ℝ) := by sorry
