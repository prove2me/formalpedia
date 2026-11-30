-- Prove2me | Theorems.hex_3b.hex_89.Thm_SYK_CLT_centeredGaussianSquare_fourth_moment
-- name    : SYK.CLT.centeredGaussianSquare_fourth_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:40.480471+00:00
-- url     : https://prove2.me/theorems/3b898e77-3c4b-5a0e-b78c-1ee1bf7175eb
-- title:
--   CLT: centered Gaussian Square fourth moment
-- statement:
--   A centered Gaussian square normalized to variance one has fourth moment `15`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L58-L110
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L58-L110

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

theorem SYK.CLT.centeredGaussianSquare_fourth_moment :
    (∫ x, centeredGaussianSquare x ^ 4 ∂gaussianReal 0 1) = 15 := by sorry
