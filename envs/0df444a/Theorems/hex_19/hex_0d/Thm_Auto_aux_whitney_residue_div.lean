-- Prove2me | Theorems.hex_19.hex_0d.Thm_Auto_aux_whitney_residue_div
-- name    : Auto.aux_whitney_residue_div
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:02:22.994871+00:00
-- url     : https://prove2.me/theorems/190d6854-2024-4ff1-832e-7e989fc52885
-- title:
--   Auto: aux whitney residue div
-- statement:
--   The Auto construction uses the aux whitney residue div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5567-L5569
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5567-L5569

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

theorem Auto.aux_whitney_residue_div (s : Fin 11) (q : ℕ) :
    (11 * q + s.1) / 11 = q := by sorry
