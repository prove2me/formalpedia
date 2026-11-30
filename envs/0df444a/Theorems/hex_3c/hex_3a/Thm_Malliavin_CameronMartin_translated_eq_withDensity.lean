-- Prove2me | Theorems.hex_3c.hex_3a.Thm_Malliavin_CameronMartin_translated_eq_withDensity
-- name    : Malliavin.CameronMartin.translated_eq_withDensity
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:43:15.90647+00:00
-- url     : https://prove2.me/theorems/3c3ae547-1d9b-4c20-bcc8-2ca7fafc0b7d
-- title:
--   Cameron Martin: translated eq with Density
-- statement:
--   The Cameron--Martin translation formula.
--
--   Source: https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L529-L531
-- source:
--   https://github.com/savarin/lean-malliavin/blob/a1a6ccc6eedbdf15fc3aebf9146d1fddfa0c8272/Malliavin/CameronMartinTheorem.lean#L529-L531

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

theorem Malliavin.CameronMartin.translated_eq_withDensity (h : Space μ) :
    translated μ h = μ.withDensity (density μ h) := by sorry
