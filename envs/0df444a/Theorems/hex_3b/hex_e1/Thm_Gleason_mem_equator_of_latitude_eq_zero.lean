-- Prove2me | Theorems.hex_3b.hex_e1.Thm_Gleason_mem_equator_of_latitude_eq_zero
-- name    : Gleason.mem_equator_of_latitude_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:34:24.051564+00:00
-- url     : https://prove2.me/theorems/3be1a677-2f7e-5b93-b4e3-efedd64f5f74
-- title:
--   Gleason: mem equator of latitude eq zero
-- statement:
--   A point of the northern hemisphere at latitude `0` is on the equator.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L95-L97
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L95-L97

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

theorem Gleason.mem_equator_of_latitude_eq_zero (hs : s ∈ northern p) (hl : latitude p s = 0) :
    s ∈ equator p := by sorry
