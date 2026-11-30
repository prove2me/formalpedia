-- Prove2me | Theorems.hex_23.hex_9e.Thm_Auto_aux_caseThree_scratch_caseThree_multiset_slot_sum_reindex
-- name    : Auto.aux_caseThree.scratch_caseThree_multiset_slot_sum_reindex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:58:55.012162+00:00
-- url     : https://prove2.me/theorems/239eb437-f0b4-53d3-811a-021f6712ed22
-- title:
--   aux case Three: scratch case Three multiset slot sum reindex
-- statement:
--   The aux case Three construction uses the scratch case Three multiset slot sum reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13572-L13610
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13572-L13610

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

theorem Auto.aux_caseThree.scratch_caseThree_multiset_slot_sum_reindex {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (j : ℤ) (v : RealPlane) :
    ((aux_hKernelGaussianMultiset γ i).map
      (fun q => ∑ e : Fin 2, ∑ r : Fin 3,
        scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e) q j v r)).sum =
      ∑ b ∈ scratch_caseThreeB,
        aux_kernelBracketProduct
          (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v := by sorry
