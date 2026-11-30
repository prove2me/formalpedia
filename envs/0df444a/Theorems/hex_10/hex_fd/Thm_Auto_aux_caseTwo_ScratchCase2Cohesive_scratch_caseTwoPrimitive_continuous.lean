-- Prove2me | Theorems.hex_10.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoPrimitive_continuous
-- name    : Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoPrimitive_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:19:17.322968+00:00
-- url     : https://prove2.me/theorems/10fdfaa2-8961-592e-9ecc-5d7143a3da23
-- title:
--   Scratch Case2 Cohesive: scratch case Two Primitive continuous
-- statement:
--   The Scratch Case2 Cohesive construction uses the scratch case Two Primitive continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10619-L10632
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L10619-L10632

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
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness

theorem Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoPrimitive_continuous {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ) :
    Continuous (scratch_caseTwoPrimitive γ hkn ι i j) := by sorry
