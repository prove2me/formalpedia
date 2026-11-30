-- Prove2me | Theorems.hex_13.hex_9a.Thm_Auto_aux_caseOne_m1_product_integrable
-- name    : Auto.aux_caseOne_m1_product_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:04:58.944759+00:00
-- url     : https://prove2.me/theorems/139a378e-ccdf-51c2-862e-f028cffcb759
-- title:
--   Auto: aux case One m1 product integrable
-- statement:
--   The Auto construction uses the aux case One m1 product integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6204-L6241
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6204-L6241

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

theorem Auto.aux_caseOne_m1_product_integrable
    (a s₀ s₁ : ℝ) (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    Integrable (fun p : ℝ =>
      scaledBracketBumpReal (3 / 2 : ℝ) s₀ (a + p) *
        scaledBracketBumpReal (3 / 2 : ℝ) s₁ p) := by sorry
