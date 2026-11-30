-- Prove2me | Theorems.hex_03.hex_7b.Thm_Gleason_cross_eq_neg_cross
-- name    : Gleason.cross_eq_neg_cross
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:59.516249+00:00
-- url     : https://prove2.me/theorems/037b7719-1df5-52f1-bf34-9b444b4ef436
-- title:
--   Gleason: cross eq neg cross
-- statement:
--   The Gleason construction uses the cross eq neg cross property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L71-L73
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L71-L73

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.cross_eq_neg_cross (x y : EuclideanSpace ℝ (Fin 3)) : cross x y = -cross y x := by sorry
