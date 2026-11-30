-- Prove2me | Theorems.hex_0d.hex_8f.Thm_Auto_aux_whitney_prismForm_zero
-- name    : Auto.aux_whitney_prismForm_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:01:22.753232+00:00
-- url     : https://prove2.me/theorems/0d8fca85-9e2d-5564-b9e7-461ba1daf6b6
-- title:
--   Auto: aux whitney prism Form zero
-- statement:
--   The Auto construction uses the aux whitney prism Form zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5647-L5650
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L5647-L5650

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

theorem Auto.aux_whitney_prismForm_zero {n : ℕ} (hn : 1 ≤ n)
    (F : NormalizedFunctionTuple n) :
    prismForm n 1 (by omega) hn (fun _ => 0) (fun q => F.1 q) = 0 := by sorry
