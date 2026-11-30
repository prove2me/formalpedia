-- Prove2me | Theorems.hex_1a.hex_b9.Thm_Gleason_inner_pole_cross_coldest
-- name    : Gleason.inner_pole_cross_coldest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:03:51.070957+00:00
-- url     : https://prove2.me/theorems/1ab9c4ea-9787-4e01-b805-8c8802a60b51
-- title:
--   Gleason: inner pole cross coldest
-- statement:
--   The point of the descent orthogonal to `s` lies on the equator: `⟪p, s × s^⊥⟫ = 0`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L115-L123
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L115-L123

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p s : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.inner_pole_cross_coldest (p s : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, cross s (coldest p s)⟫_ℝ = 0 := by sorry
