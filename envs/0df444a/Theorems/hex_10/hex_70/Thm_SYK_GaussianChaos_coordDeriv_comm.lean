-- Prove2me | Theorems.hex_10.hex_70.Thm_SYK_GaussianChaos_coordDeriv_comm
-- name    : SYK.GaussianChaos.coordDeriv_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:59:49.633448+00:00
-- url     : https://prove2.me/theorems/1070cfc5-9d6a-5f6d-a732-ea68a71ffb45
-- title:
--   Gaussian Chaos: coord Deriv comm
-- statement:
--   Coordinate derivatives commute for a twice continuously differentiable function.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L633-L647
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L633-L647

module
public import Definitions.hex_23.hex_1b.Def_SYK_Probability_GaussianChaos_Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Definitions.hex_f7.hex_82.Def_SYK_Probability_GaussianChaos_HermiteIBP
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open SYK SYK.GaussianChaos
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SYK.GaussianChaos.coordDeriv_comm (i j : ι) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) :
    coordDeriv i (coordDeriv j f) = coordDeriv j (coordDeriv i f) := by sorry
