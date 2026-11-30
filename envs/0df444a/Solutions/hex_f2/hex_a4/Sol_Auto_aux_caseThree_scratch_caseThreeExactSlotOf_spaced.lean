-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeExactSlotOf_spaced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:31:56.153468+00:00
-- url     : https://prove2.me/submissions/437762d0-b61d-4ec3-b77c-95ff75690d18

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_64.hex_58.Thm_Auto_max_mem_A


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseThree
theorem _root_.solution (lam : ℤ → ℝ) (hlam : SpacedSequence lam)
    (q : SequencePair × Fin 2) (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (r : Fin 3) :
    ∀ s : Fin 2, SpacedSequence ((scratch_caseThreeExactSlotOf lam q r).1 s) := by
  by_cases hqu : q.2 = 0
  · by_cases hr0 : r = 0
    · intro s
      fin_cases s
      · simpa [scratch_caseThreeExactSlotOf, hqu, hr0, aux_sequencePairOf] using hq 0
      · simp only [scratch_caseThreeExactSlotOf, dif_pos hqu, if_pos hr0,
          aux_sequencePairOf]
        change SpacedSequence (scratch_caseThreeLambdaMaxSecondScale lam q)
        unfold scratch_caseThreeLambdaMaxSecondScale
        exact max_mem_A hlam (hq 1)
    · by_cases hr1 : r = 1
      · intro s
        fin_cases s
        · simpa [scratch_caseThreeExactSlotOf, hqu, hr0, hr1, aux_sequencePairOf] using hlam
        · simp only [scratch_caseThreeExactSlotOf, dif_pos hqu, if_neg hr0, if_pos hr1,
            aux_sequencePairOf]
          change SpacedSequence (scratch_caseThreeMaxScale q)
          unfold scratch_caseThreeMaxScale
          exact max_mem_A (hq 0) (hq 1)
      · intro s
        fin_cases s
        · simpa [scratch_caseThreeExactSlotOf, hqu, hr0, hr1, aux_sequencePairOf] using hlam
        · simp only [scratch_caseThreeExactSlotOf, dif_pos hqu, if_neg hr0, if_neg hr1,
            aux_sequencePairOf]
          change SpacedSequence (scratch_caseThreeMaxScale q)
          unfold scratch_caseThreeMaxScale
          exact max_mem_A (hq 0) (hq 1)
  · by_cases hr0 : r = 0
    · intro s
      fin_cases s
      · simp only [scratch_caseThreeExactSlotOf, dif_neg hqu, if_pos hr0,
          aux_sequencePairOf]
        change SpacedSequence (scratch_caseThreeLambdaMaxFirstScale lam q)
        unfold scratch_caseThreeLambdaMaxFirstScale
        exact max_mem_A hlam (hq 0)
      · simpa [scratch_caseThreeExactSlotOf, hqu, hr0, aux_sequencePairOf] using hq 1
    · simpa [scratch_caseThreeExactSlotOf, hqu, hr0] using hq
end Auto.aux_caseThree
