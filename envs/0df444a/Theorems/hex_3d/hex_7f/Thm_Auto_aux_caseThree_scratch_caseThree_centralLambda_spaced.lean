-- Prove2me | Theorems.hex_3d.hex_7f.Thm_Auto_aux_caseThree_scratch_caseThree_centralLambda_spaced
-- name    : Auto.aux_caseThree.scratch_caseThree_centralLambda_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:45:44.189142+00:00
-- url     : https://prove2.me/theorems/3d7fb677-36a2-5142-b2ab-3c8be5f42026
-- title:
--   aux case Three: scratch case Three central Lambda spaced
-- statement:
--   The aux case Three construction uses the scratch case Three central Lambda spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13015-L13020
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L13015-L13020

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

theorem Auto.aux_caseThree.scratch_caseThree_centralLambda_spaced {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (l : ℤ) (e : Fin 2) :
    SpacedSequence (fun j => γ.scales i 1 (j + l + (e : ℤ) - 1)) := by sorry
