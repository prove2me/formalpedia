-- Prove2me | Theorems.hex_33.hex_6d.Thm_Gleason_Frame_orthonormal
-- name    : Gleason.Frame.orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:02:58.691047+00:00
-- url     : https://prove2.me/theorems/336d5153-9a98-41c4-8184-77fa4aa50993
-- title:
--   Frame: orthonormal
-- statement:
--   The Frame construction uses the orthonormal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L118-L119
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L118-L119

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

theorem Gleason.Frame.orthonormal : Orthonormal ℝ ![p, q, r] := by sorry
