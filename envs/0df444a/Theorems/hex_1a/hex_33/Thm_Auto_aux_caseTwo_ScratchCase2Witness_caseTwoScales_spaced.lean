-- Prove2me | Theorems.hex_1a.hex_33.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoScales_spaced
-- name    : Auto.aux_caseTwo.ScratchCase2Witness.caseTwoScales_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:58:12.596028+00:00
-- url     : https://prove2.me/theorems/1a333509-7699-5960-b384-477c6232fc07
-- title:
--   Scratch Case2 Witness: case Two Scales spaced
-- statement:
--   The Scratch Case2 Witness construction uses the case Two Scales spaced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10176-L10181
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10176-L10181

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
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Witness.caseTwoScales_spaced {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (lam : ℤ → ℝ) (hlam : SpacedSequence lam) (b : ℕ)
    (m : Fin 2 → ℕ) (r : Fin 2) :
    SpacedSequence (caseTwoScales γ i lam b m r) := by sorry
