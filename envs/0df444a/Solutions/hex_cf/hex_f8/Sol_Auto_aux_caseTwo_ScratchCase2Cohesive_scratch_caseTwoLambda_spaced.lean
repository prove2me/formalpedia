-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoLambda_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:11:24.756172+00:00
-- url     : https://prove2.me/submissions/7001ebcf-ae98-427f-8d2e-8ce5e8cd2a52

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_d3.hex_a0.Thm_Auto_shift_mem_A
public import Theorems.hex_9c.hex_a1.Thm_Auto_smul_mem_A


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
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) : SpacedSequence (scratch_caseTwoLambda γ ι i) := by
  unfold scratch_caseTwoLambda
  simpa [sub_eq_add_neg, add_assoc] using
    (smul_mem_A (shift_mem_A (γ.scales_spaced i 1)
      (-(geometricDelta γ : ℤ) - 1)) (zpow_pos (by norm_num) _))
end Auto.aux_caseTwo.ScratchCase2Cohesive
