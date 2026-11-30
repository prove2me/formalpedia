-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_scale_mul_scaledBracketBump_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:08:13.193129+00:00
-- url     : https://prove2.me/submissions/4a522190-8a92-4c2d-9655-3ac3f2da87ac

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution (N : ℕ) (s x : ℝ) (hs : 0 < s) :
    s * scaledBracketBump N s x ≤ 1 := by
  unfold scaledBracketBump
  rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  apply pow_le_one₀
  · exact inv_nonneg.mpr (by positivity)
  · apply inv_le_one_of_one_le₀
    linarith [abs_nonneg (s⁻¹ * x)]
end Auto.aux_caseTwo
