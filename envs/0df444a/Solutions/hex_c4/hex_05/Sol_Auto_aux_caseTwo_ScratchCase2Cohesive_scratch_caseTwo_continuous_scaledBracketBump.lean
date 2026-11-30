-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_continuous_scaledBracketBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:11:16.892356+00:00
-- url     : https://prove2.me/submissions/3aa14358-45e3-4bce-81bf-b5bfcd88f0af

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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution (N : ℕ) (s : ℝ) :
    Continuous (fun x : ℝ => scaledBracketBump N s x) := by
  unfold scaledBracketBump
  have hbase : Continuous (fun x : ℝ => 1 + |s⁻¹ * x|) := by fun_prop
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro x
  exact (hbase.continuousAt.inv₀ (ne_of_gt (by positivity))).pow N
end Auto.aux_caseTwo.ScratchCase2Cohesive
