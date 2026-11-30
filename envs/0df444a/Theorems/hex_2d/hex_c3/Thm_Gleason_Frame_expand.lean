-- Prove2me | Theorems.hex_2d.hex_c3.Thm_Gleason_Frame_expand
-- name    : Gleason.Frame.expand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:20:51.927867+00:00
-- url     : https://prove2.me/theorems/2dc36179-b23e-4260-9406-c3c72aff138e
-- title:
--   Frame: expand
-- statement:
--   The expansion `s = ⟪p,s⟫ p + ⟪q,s⟫ q + ⟪r,s⟫ r`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L133-L138
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L133-L138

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

theorem Gleason.Frame.expand (s : EuclideanSpace ℝ (Fin 3)) :
    s = ⟪p, s⟫_ℝ • p + ⟪q, s⟫_ℝ • q + ⟪r, s⟫_ℝ • r := by sorry
