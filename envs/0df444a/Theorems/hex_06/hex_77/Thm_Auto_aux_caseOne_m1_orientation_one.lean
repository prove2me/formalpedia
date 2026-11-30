-- Prove2me | Theorems.hex_06.hex_77.Thm_Auto_aux_caseOne_m1_orientation_one
-- name    : Auto.aux_caseOne_m1_orientation_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:10:57.042762+00:00
-- url     : https://prove2.me/theorems/06775779-7592-57a6-93ba-24a9b78de121
-- title:
--   Auto: aux case One m1 orientation one
-- statement:
--   The single orientation-one occurrence in the positive-horizontal case is
--   controlled by its M₁ term in exact `W 1` coordinates.  The factor `2` only
--   absorbs `√2 ≤ 2`; the output scale pair is `(√2 * λ, t₁)`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6248-L6408
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6248-L6408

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

theorem Auto.aux_caseOne_m1_orientation_one (w₀ w₁ lam t₀ t₁ : ℝ)
    (hlam : 0 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₀lam : t₀ ≤ lam) :
    (∫ p : ℝ,
      (scaledBracketBumpReal 2 lam w₀ + scaledBracketBumpReal 2 lam (w₀ + p)) *
        scaledBracketBumpReal (3 / 2 : ℝ) t₀ (Real.sqrt 2 * p) *
          scaledBracketBumpReal 2 t₁ (Real.sqrt 2 * w₁)) ≤
      2 * (C_twoBumpEstimate (3 / 2) (3 / 2) + 4) *
        scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w₀) *
          scaledBracketBumpReal (3 / 2 : ℝ) t₁ (Real.sqrt 2 * w₁) := by sorry
