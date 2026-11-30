-- Prove2me | Theorems.hex_35.hex_8b.Thm_Gleason_pole_mem_northern
-- name    : Gleason.pole_mem_northern
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:32:20.1098+00:00
-- url     : https://prove2.me/theorems/358bd01a-4797-4fb8-9dd6-6c61d0b3bae4
-- title:
--   Gleason: pole mem northern
-- statement:
--   The Gleason construction uses the pole mem northern property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L79-L80
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L79-L80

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

theorem Gleason.pole_mem_northern (hp : ‖p‖ = 1) : p ∈ northern p := by sorry
