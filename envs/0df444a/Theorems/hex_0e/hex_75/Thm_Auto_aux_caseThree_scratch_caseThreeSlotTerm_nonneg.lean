-- Prove2me | Theorems.hex_0e.hex_75.Thm_Auto_aux_caseThree_scratch_caseThreeSlotTerm_nonneg
-- name    : Auto.aux_caseThree.scratch_caseThreeSlotTerm_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:20:54.503744+00:00
-- url     : https://prove2.me/theorems/0e75e514-db87-5746-b863-c52293e157c9
-- title:
--   aux case Three: scratch case Three Slot Term nonneg
-- statement:
--   The aux case Three construction uses the scratch case Three Slot Term nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13329-L13335
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13329-L13335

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

theorem Auto.aux_caseThree.scratch_caseThreeSlotTerm_nonneg
    (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (q : SequencePair × Fin 2)
    (hq : ∀ s : Fin 2, SpacedSequence (q.1 s)) (j : ℤ) (v : RealPlane) (r : Fin 3) :
    0 ≤ scratch_caseThreeSlotTerm lam q j v r := by sorry
