-- Prove2me | Theorems.hex_42.hex_ea.Thm_Gleason_Frame_cross_q_r
-- name    : Gleason.Frame.cross_q_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:19:53.231837+00:00
-- url     : https://prove2.me/theorems/42ea3be3-7af0-45ff-abd8-ff0c56316e47
-- title:
--   Frame: cross q r
-- statement:
--   The Frame construction uses the cross q r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L126-L128
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L126-L128

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.Frame
variable {p q r : EuclideanSpace ℝ (Fin 3)} (F : Frame p q r)
include F

theorem Gleason.Frame.cross_q_r : cross q r = p := by sorry
