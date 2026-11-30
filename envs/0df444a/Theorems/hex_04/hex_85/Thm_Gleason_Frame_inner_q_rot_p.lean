-- Prove2me | Theorems.hex_04.hex_85.Thm_Gleason_Frame_inner_q_rot_p
-- name    : Gleason.Frame.inner_q_rot_p
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:04.814637+00:00
-- url     : https://prove2.me/theorems/0485ff6e-8c55-4519-b556-f83f902454dc
-- title:
--   Frame: inner q rot p
-- statement:
--   The Frame construction uses the inner q rot p property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L161-L163
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L161-L163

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

theorem Gleason.Frame.inner_q_rot_p (s : EuclideanSpace ℝ (Fin 3)) : ⟪q, rot p s⟫_ℝ = -⟪r, s⟫_ℝ := by sorry
