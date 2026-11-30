-- Prove2me | Theorems.hex_15.hex_66.Thm_Auto_aux_vanishingDiagonalDirection_coords
-- name    : Auto.aux_vanishingDiagonalDirection_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:55:12.288326+00:00
-- url     : https://prove2.me/theorems/1566badf-cfff-5ec8-8a14-9fd5cf98417e
-- title:
--   Auto: aux vanishing Diagonal Direction coords
-- statement:
--   The Auto construction uses the aux vanishing Diagonal Direction coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1280-L1285
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/OnDiagonalOffDiagonal.lean#L1280-L1285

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

theorem Auto.aux_vanishingDiagonalDirection_coords (v : RealPlane) (q : ℝ) :
    ((WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) -
      q • aux_vanishingDiagonalDirection) 0 = v.1 - q ∧
    ((WithLp.toLp 2 ![v.1, v.2] : EuclideanSpace ℝ (Fin 2)) -
      q • aux_vanishingDiagonalDirection) 1 = v.2 - q := by sorry
