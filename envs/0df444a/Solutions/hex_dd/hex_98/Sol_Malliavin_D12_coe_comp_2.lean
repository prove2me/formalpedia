-- Prove2me | solution 2 for Malliavin.D12.coe_comp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:03.658473+00:00
-- url     : https://prove2.me/submissions/1825f537-8fa9-43a3-9431-b07541568d31

import Definitions.hex_80.hex_aa.Def_Malliavin_DualDerivative
import Definitions.hex_48.hex_95.Def_Malliavin_ChainRule
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
open Malliavin
open CameronMartin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  (μ : Measure W) [IsGaussian μ]
variable {φ : ℝ → ℝ} {K : ℝ≥0}
theorem solution (hφ : ContDiff ℝ 1 φ) (hK : ∀ x, ‖deriv φ x‖₊ ≤ K) (F : D12 μ) :
    (D12.comp μ hφ hK F : Lp ℝ 2 μ) = (memLp_comp_of_deriv_le μ hφ hK F).toLp _ := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
