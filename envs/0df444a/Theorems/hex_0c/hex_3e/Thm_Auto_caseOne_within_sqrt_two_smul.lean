-- Prove2me | Theorems.hex_0c.hex_3e.Thm_Auto_caseOne_within_sqrt_two_smul
-- name    : Auto.caseOne_within_sqrt_two_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:58:46.947243+00:00
-- url     : https://prove2.me/theorems/0c3e23cc-39c8-55ce-8e5a-7935852f3196
-- title:
--   Auto: case One within sqrt two smul
-- statement:
--   A scale and its `√2` rescaling are at sequence distance at most one.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5050-L5066
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5050-L5066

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

theorem Auto.caseOne_within_sqrt_two_smul (a : ℤ → ℝ) (ha : SpacedSequence a) :
    WithinSequenceDistance a (fun j => Real.sqrt 2 * a j) 1 := by sorry
