-- Prove2me | Theorems.hex_04.hex_77.Thm_SYK_GaussianChaos_integrable_of_euclidean_expBound
-- name    : SYK.GaussianChaos.integrable_of_euclidean_expBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T10:57:15.820398+00:00
-- url     : https://prove2.me/theorems/0477a84b-ac38-51f8-9aab-d6e4000689bd
-- title:
--   Gaussian Chaos: integrable of euclidean exp Bound
-- statement:
--   A continuous function with an exponential Euclidean-norm bound is
--   integrable against the finite product standard Gaussian.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L262-L276
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteIBP.lean#L262-L276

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
omit [DecidableEq ι]

theorem SYK.GaussianChaos.integrable_of_euclidean_expBound
    (h : (ι → ℝ) → ℝ) (hh : Continuous h)
    (C c : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hb : ∀ g, |h g| ≤
      C * Real.exp (c * ‖(WithLp.toLp 2 g : EuclideanSpace ℝ ι)‖)) :
    Integrable h (Measure.pi fun _ : ι => gaussianReal 0 1) := by sorry
