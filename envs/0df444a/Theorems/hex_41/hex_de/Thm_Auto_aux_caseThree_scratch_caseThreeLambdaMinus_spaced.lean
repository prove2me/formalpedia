-- Prove2me | Theorems.hex_41.hex_de.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaMinus_spaced
-- name    : Auto.aux_caseThree.scratch_caseThreeLambdaMinus_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:42:51.284133+00:00
-- url     : https://prove2.me/theorems/41de812e-a1c8-534b-ac84-48b45a89429d
-- title:
--   aux case Three: scratch case Three Lambda Minus spaced
-- statement:
--   The aux case Three construction uses the scratch case Three Lambda Minus spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11995-L12001
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L11995-L12001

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

theorem Auto.aux_caseThree.scratch_caseThreeLambdaMinus_spaced {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) (i : Fin γ.k) :
    SpacedSequence (scratch_caseThreeLambdaMinus γ ι i) := by sorry
