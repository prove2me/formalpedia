-- Prove2me | Theorems.hex_47.hex_01.Thm_Auto_aux_caseOne_m1_slot_zero
-- name    : Auto.aux_caseOne_m1_slot_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:26:48.150182+00:00
-- url     : https://prove2.me/theorems/47010067-21d0-5d97-8084-2bbbd20ad446
-- title:
--   Auto: aux case One m1 slot zero
-- statement:
--   The orientation-one M₁ product is exactly slot zero of the shared
--   five-slot occurrence package.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7233-L7240
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7233-L7240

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

theorem Auto.aux_caseOne_m1_slot_zero
    (lam : ℤ → ℝ) (q : SequencePair × Fin 2) (j : ℤ) (w₀ w₁ : ℝ)
    (hqu : q.2 = 1) :
    scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam j) (Real.sqrt 2 * w₀) *
        scaledBracketBumpReal (3 / 2 : ℝ) (q.1 1 j) (Real.sqrt 2 * w₁) =
      aux_caseOneExactSlotTerm lam q j (w₀ - w₁, w₀ + w₁) 0 := by sorry
