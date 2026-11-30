-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_gaussDominationCase3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:15:16.069912+00:00
-- url     : https://prove2.me/submissions/92063567-b277-4ce2-8603-c3050a10629b

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_cd.hex_00.Thm_Auto_aux_caseThree_scratch_gaussDominationCase3_of_cap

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
    (hcentral : ι.1.2.natAbs ≤ geometricDelta γ) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase3 := by
  exact scratch_gaussDominationCase3_of_cap γ hkn i ι hzero hcentral
    (by norm_num [C_gaussianDominationCombinedCard])
end Auto.aux_caseThree
