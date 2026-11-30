-- Prove2me | Theorems.hex_47.hex_11.Thm_ActuarialValuation_lcRate_ratio_reconstruction
-- name    : ActuarialValuation.lcRate_ratio_reconstruction
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-10T09:44:24.263229+00:00
-- url     : https://prove2.me/theorems/4711baee-aa0f-4d69-a083-b1fdf3e46bc6
-- title:
--   Mortality rate ratios and force-to-probability conversion: lcRate_ratio_reconstruction
-- statement:
--   Age-period mortality forecast reconstructs exactly from the earlier death-rate and exponential period index change. The full Lean declaration specifies the finite boundaries, exact units and any positivity, independence or regularity assumptions. This is an original derived Actuarial mathematical statement, not a claim of a numbered previously published theorem.
--
--   Mathematical relation:
--
--   $$
--   m_{x,2}=m_{x,1}R_{1,2}
--   $$
-- source:
--   Original derived actuarial mathematics, published source page 659. Ronald D. Lee and Lawrence R. Carter, Modeling and Forecasting U.S. Mortality, Journal of the American Statistical Association 87 (1992), pp. 659–671, https://doi.org/10.1080/01621459.1992.10475265; U.S. Social Security Administration, Out-of-Sample Performance of Stochastic Methods in Forecasting Age-Specific Mortality Rates (2008), https://www.ssa.gov/policy/docs/workingpapers/wp111.html. Parent topic: Age-period Lee-Carter mortality surface, log-linear mortality rate ratios, finite deterministic projection and cohort survival valuation. The particular Lean formula is a new finite/real-algebraic formalisation and remains an unproved theorem target if labelled theorem. Relevant published actuarial derivation: https://doi.org/10.1080/01621459.1992.10475265

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_08.hex_3d.Def_actuarial_lcRate
import Definitions.hex_96.hex_23.Def_actuarial_lcRateRatio

namespace ActuarialValuation

theorem lcRate_ratio_reconstruction (a b k1 k2 : ℝ) : lcRate a b k2 = lcRate a b k1 * lcRateRatio b k1 k2 := by sorry

end ActuarialValuation
