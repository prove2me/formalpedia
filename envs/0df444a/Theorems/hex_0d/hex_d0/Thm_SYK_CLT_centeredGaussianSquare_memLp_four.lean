-- Prove2me | Theorems.hex_0d.hex_d0.Thm_SYK_CLT_centeredGaussianSquare_memLp_four
-- name    : SYK.CLT.centeredGaussianSquare_memLp_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:14.993141+00:00
-- url     : https://prove2.me/theorems/0dd09bcb-9257-5c58-9c20-de787ba08a0d
-- title:
--   CLT: centered Gaussian Square mem Lp four
-- statement:
--   The fourth-moment calculation also supplies the `L⁴` input for finite sums.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L113-L124
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L113-L124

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

theorem SYK.CLT.centeredGaussianSquare_memLp_four :
    MemLp centeredGaussianSquare 4 (gaussianReal 0 1) := by sorry
