-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThreeSlotNat_distance_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:37:20.539474+00:00
-- url     : https://prove2.me/submissions/cc254815-77ae-4bf0-abdc-adf2d8cd9581

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_56.hex_23.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoOccurrence_mem
public import Theorems.hex_51.hex_11.Thm_Auto_aux_caseThree_scratch_caseThreeExactSlotOf_distance_bound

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
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (ι : MultiplierIndex γ) (i : Fin γ.k)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) (b : ℕ) :
    sequencePairDistance
      (scratch_caseThreeSlotNat γ i (scratch_caseThreeLambdaMinus γ ι i)
        (scratch_caseThreeLambdaPlus γ ι i) b).1 ≤
        ((2 * geometricDelta γ : ℕ) : WithTop ℕ) := by
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let k : Fin P.card := Fin.cast (aux_hKernelGaussianMultiset_card γ i).symm
    (scratch_caseThreeSlotIndex b).1.1
  let q : SequencePair × Fin 2 := caseTwoOccurrence P k
  let e : Fin 2 := (scratch_caseThreeSlotIndex b).1.2
  have hqmem : q ∈ P := caseTwoOccurrence_mem P k
  have hslot := scratch_caseThreeExactSlotOf_distance_bound γ ι i hcentral e q
    (by simpa [P] using hqmem) (scratch_caseThreeSlotIndex b).2
  simpa [scratch_caseThreeSlotNat, P, k, q, e] using hslot
end Auto.aux_caseThree
