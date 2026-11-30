-- Prove2me | Theorems.hex_26.hex_22.Thm_SYK_CLT_centeredGaussianSquare_eval_memLp_four
-- name    : SYK.CLT.centeredGaussianSquare_eval_memLp_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:40.660773+00:00
-- url     : https://prove2.me/theorems/2622eb6d-07a6-55ce-9aad-e8e0d2bd6c2f
-- title:
--   CLT: centered Gaussian Square eval mem Lp four
-- statement:
--   Each coordinate of a product standard Gaussian has its centered square in L⁴.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L127-L136
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Quadratic/GaussianFourthMoment.lean#L127-L136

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

theorem SYK.CLT.centeredGaussianSquare_eval_memLp_four {ι : Type*} [Fintype ι] (i : ι) :
    MemLp (fun g : ι → ℝ => centeredGaussianSquare (g i)) 4
      (gaussianCouplings ι) := by sorry
