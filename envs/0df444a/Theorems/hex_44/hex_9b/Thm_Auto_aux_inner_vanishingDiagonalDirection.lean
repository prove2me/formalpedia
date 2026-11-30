-- Prove2me | Theorems.hex_44.hex_9b.Thm_Auto_aux_inner_vanishingDiagonalDirection
-- name    : Auto.aux_inner_vanishingDiagonalDirection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:09.407035+00:00
-- url     : https://prove2.me/theorems/449ba344-3707-523a-92c8-8c3913dcc67c
-- title:
--   Auto: aux inner vanishing Diagonal Direction
-- statement:
--   The Auto construction uses the aux inner vanishing Diagonal Direction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1246-L1250
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1246-L1250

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

theorem Auto.aux_inner_vanishingDiagonalDirection
    (xi : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ aux_vanishingDiagonalDirection xi = xi 0 + xi 1 := by sorry
