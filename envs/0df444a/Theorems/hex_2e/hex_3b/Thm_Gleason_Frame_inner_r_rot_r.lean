-- Prove2me | Theorems.hex_2e.hex_3b.Thm_Gleason_Frame_inner_r_rot_r
-- name    : Gleason.Frame.inner_r_rot_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:00:58.531809+00:00
-- url     : https://prove2.me/theorems/2e3b6d7b-8cb3-535d-8895-ffa371c34d20
-- title:
--   Frame: inner r rot r
-- statement:
--   The Frame construction uses the inner r rot r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L178-L179
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L178-L179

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

theorem Gleason.Frame.inner_r_rot_r (s : EuclideanSpace ℝ (Fin 3)) : ⟪r, rot r s⟫_ℝ = ⟪r, s⟫_ℝ := by sorry
