-- Prove2me | Theorems.hex_41.hex_e8.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_u0_threeBump_raw
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_u0_threeBump_raw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:11:39.717802+00:00
-- url     : https://prove2.me/theorems/41e8ed30-bb73-591c-9694-b0ebafe552ec
-- title:
--   Scratch Case2 Fourier: scratch case Two u0 three Bump raw
-- statement:
--   The three-bump part of a Case-2 orientation-zero occurrence, before the
--   orthogonal-coordinate split.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8635-L8759
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8635-L8759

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
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.scratch_caseTwo_u0_threeBump_raw (v₀ v₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) :
    (∫ p : ℝ, scaledBracketBump 2 lam p *
      scaledBracketBump 2 t₀ (v₀ - p) * scaledBracketBump 2 t₁ (v₁ - p)) ≤
      C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        (scaledBracketBump 2 t₀ v₀ *
            scaledBracketBump 2 (max lam t₁) v₁ +
          scaledBracketBump 2 lam v₀ *
            scaledBracketBump 2 (max t₀ t₁) (v₀ - v₁)) := by sorry
