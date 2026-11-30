-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_u1_bound_to_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:31:32.742151+00:00
-- url     : https://prove2.me/submissions/42901af8-a094-44e5-abe3-566198b30aed

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_43.hex_11.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_u1_output_le_slots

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
theorem _root_.solution
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s))
    (j : ℤ) (v : RealPlane) (hqu : q.2 = 1)
    (I K : ℝ) (hK : 0 ≤ K)
    (hmain : I ≤ K * aux_kernelBracketProduct q j v) :
    I ≤ K * ∑ s : Fin 5, scratch_caseTwoSlotTerm lam q j v s := by
  have hslots := scratch_caseTwo_u1_output_le_slots lam hlam q hq j v hqu
  exact hmain.trans (mul_le_mul_of_nonneg_left hslots hK)
end Auto.aux_caseTwo.ScratchCase2Cohesive
