-- Prove2me | Theorems.hex_32.hex_ca.Thm_Malliavin_CameronMartin_integral_exp_coe
-- name    : Malliavin.CameronMartin.integral_exp_coe
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:43:19.322286+00:00
-- url     : https://prove2.me/theorems/32ca5a4b-feec-58eb-8f1c-37fabe6e0713
-- title:
--   Cameron Martin: integral exp coe
-- statement:
--   The exponential moment of a first-chaos representative is its Gaussian normalizer.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L392-L398
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L392-L398

import Definitions.hex_21.hex_48.Def_Malliavin_CameronMartin
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Real Topology
noncomputable section
universe u v u_1 u_2 u_3 u_4 u_5 u_6 u_8
open Malliavin Malliavin.CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]

theorem Malliavin.CameronMartin.integral_exp_coe (h : Space μ) :
    ∫ x, Real.exp ((h : Lp ℝ 2 μ) x) ∂μ = Real.exp (‖h‖ ^ 2 / 2) := by sorry
