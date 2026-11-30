-- Prove2me | Theorems.hex_3a.hex_3d.Thm_Auto_aux_caseThree_scratch_caseThree_twoLambda_occurrence_to_slots
-- name    : Auto.aux_caseThree.scratch_caseThree_twoLambda_occurrence_to_slots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:58:55.156151+00:00
-- url     : https://prove2.me/theorems/3a3d0501-1c1b-58f2-89e4-22b028a6ba5b
-- title:
--   aux case Three: scratch case Three two Lambda occurrence to slots
-- statement:
--   The two central rho scales for one H-package occurrence are controlled by
--   the six decoder slots attached to that occurrence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13512-L13555
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13512-L13555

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

theorem Auto.aux_caseThree.scratch_caseThree_twoLambda_occurrence_to_slots
    (lamMinus lamPlus : ℤ → ℝ) (hminus : SpacedSequence lamMinus)
    (hplus : SpacedSequence lamPlus) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (v : RealPlane) :
    (∫ p : ℝ,
      (scaledBracketBump 2 (lamMinus j) p + scaledBracketBump 2 (lamPlus j) p) *
        aux_kernelBracketProduct q j (v.1 - p, v.2 - p)) ≤
      (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        ∑ e : Fin 2, ∑ r : Fin 3,
          scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e) q j v r := by sorry
