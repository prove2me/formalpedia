-- Prove2me | Theorems.hex_34.hex_fd.Thm_Gleason_inner_rot_eq_inner_rotInv
-- name    : Gleason.inner_rot_eq_inner_rotInv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:21:39.183527+00:00
-- url     : https://prove2.me/theorems/34fdf9c5-9a21-4a72-81b3-fadc351f2bea
-- title:
--   Gleason: inner rot eq inner rot Inv
-- statement:
--   `⟪n, rot p s⟫ = ⟪rotInv p n, s⟫`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L190-L195
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L190-L195

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.inner_rot_eq_inner_rotInv (p n s : EuclideanSpace ℝ (Fin 3)) :
    ⟪n, rot p s⟫_ℝ = ⟪rotInv p n, s⟫_ℝ := by sorry
