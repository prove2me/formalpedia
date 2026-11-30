-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_gaussDominationCase3_of_cap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:14:18.816363+00:00
-- url     : https://prove2.me/submissions/59044e33-50ee-49ba-bf8b-9359cf6117e5

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_41.hex_de.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaMinus_spaced
public import Theorems.hex_b9.hex_4d.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaPlus_spaced
public import Theorems.hex_44.hex_97.Thm_Auto_aux_caseThree_scratch_caseThreeScales_spaced
public import Theorems.hex_b7.hex_63.Thm_Auto_aux_caseThree_scratch_caseThreeScales_distance_bound
public import Theorems.hex_89.hex_ed.Thm_Auto_aux_caseThree_scratch_caseThree_witness_of_side_conditions
public import Theorems.hex_12.hex_e8.Thm_Auto_aux_caseThree_scratch_caseThree_card_le_of_cap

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
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hzero : ι.1.1 = 0)
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ)
    (hcap : 36 ≤ C_gaussianDominationCombinedCard) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by
  apply scratch_caseThree_witness_of_side_conditions γ hkn ι i hzero
  · exact scratch_caseThree_card_le_of_cap hcap
  · intro b hb m r
    exact scratch_caseThreeScales_spaced γ i
      (scratch_caseThreeLambdaMinus γ ι i) (scratch_caseThreeLambdaPlus γ ι i)
      (scratch_caseThreeLambdaMinus_spaced γ ι i)
      (scratch_caseThreeLambdaPlus_spaced γ ι i) b m r
  · intro b hb m
    calc
      sequencePairDistance
          (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
            (scratch_caseThreeLambdaPlus γ ι i) b m) ≤
          (C_gaussianDominationCombinedDistance : WithTop ℕ) *
            ((geometricDelta γ + aux_natPairWeight m : ℕ) : WithTop ℕ) :=
        scratch_caseThreeScales_distance_bound γ ι i hcentral b m
      _ ≤ (C_gaussianDominationCombinedDistance : WithTop ℕ) *
            ((geometricDelta γ + ι.1.1.natAbs + aux_natPairWeight m : ℕ) : WithTop ℕ) := by
        gcongr
        exact Nat.le_add_right _ _
end Auto.aux_caseThree
