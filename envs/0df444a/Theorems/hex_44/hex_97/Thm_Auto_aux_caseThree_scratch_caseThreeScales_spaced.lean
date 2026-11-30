-- Prove2me | Theorems.hex_44.hex_97.Thm_Auto_aux_caseThree_scratch_caseThreeScales_spaced
-- name    : Auto.aux_caseThree.scratch_caseThreeScales_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:40:54.126932+00:00
-- url     : https://prove2.me/theorems/44979e64-0ed5-4683-9652-5f3d49e7c313
-- title:
--   aux case Three: scratch case Three Scales spaced
-- statement:
--   The aux case Three construction uses the scratch case Three Scales spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12824-L12831
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L12824-L12831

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

theorem Auto.aux_caseThree.scratch_caseThreeScales_spaced {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lamMinus lamPlus : ℤ → ℝ)
    (hminus : SpacedSequence lamMinus) (hplus : SpacedSequence lamPlus) (b : ℕ)
    (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (scratch_caseThreeScales γ i lamMinus lamPlus b m r) := by sorry
