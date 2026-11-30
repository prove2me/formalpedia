-- Prove2me | Theorems.hex_0b.hex_6e.Thm_Gleason_Frame_hrr
-- name    : Gleason.Frame.hrr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:57:27.737905+00:00
-- url     : https://prove2.me/theorems/0b6e3d17-3fc0-4ecf-98e5-fd2bf1396583
-- title:
--   Frame: hrr
-- statement:
--   The Frame construction uses the hrr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L116-L116
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L116-L116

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

theorem Gleason.Frame.hrr : ⟪r, r⟫_ℝ = 1 := by sorry
