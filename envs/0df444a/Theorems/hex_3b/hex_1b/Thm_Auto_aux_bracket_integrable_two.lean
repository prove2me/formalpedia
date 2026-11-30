-- Prove2me | Theorems.hex_3b.hex_1b.Thm_Auto_aux_bracket_integrable_two
-- name    : Auto.aux_bracket_integrable_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:56:55.327169+00:00
-- url     : https://prove2.me/theorems/3b1b472a-211c-445c-90b6-817e4a3a3abf
-- title:
--   Auto: aux bracket integrable two
-- statement:
--   The Auto construction uses the aux bracket integrable two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1797-L1803
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1797-L1803

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section

theorem Auto.aux_bracket_integrable_two : Integrable (fun x : ℝ => bracketBump x ^ 2) := by sorry
