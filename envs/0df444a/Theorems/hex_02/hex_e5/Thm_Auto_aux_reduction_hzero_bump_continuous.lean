-- Prove2me | Theorems.hex_02.hex_e5.Thm_Auto_aux_reduction_hzero_bump_continuous
-- name    : Auto.aux_reduction_hzero_bump_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:31:42.861604+00:00
-- url     : https://prove2.me/theorems/02e534f0-2cfc-5ba5-9363-5a96b6130248
-- title:
--   Auto: aux reduction hzero bump continuous
-- statement:
--   Continuity of a bracket bump, used for the height-zero integrability checks.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3978-L3985
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalMainArgument.lean#L3978-L3985

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_reduction_hzero_bump_continuous (N s : ℝ) :
    Continuous (fun x : ℝ => scaledBracketBumpReal N s x) := by sorry
