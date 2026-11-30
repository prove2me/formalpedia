-- Prove2me | Theorems.hex_3a.hex_24.Thm_Gleason_norm_rotInv
-- name    : Gleason.norm_rotInv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:21:19.998245+00:00
-- url     : https://prove2.me/theorems/3a24fa0c-6e0b-562b-b75a-230403551074
-- title:
--   Gleason: norm rot Inv
-- statement:
--   The Gleason construction uses the norm rot Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L197-L207
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L197-L207

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.norm_rotInv {p n : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (hn : ‖n‖ = 1) :
    ‖rotInv p n‖ = 1 := by sorry
