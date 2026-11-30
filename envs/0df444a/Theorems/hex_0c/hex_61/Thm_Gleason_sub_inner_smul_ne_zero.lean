-- Prove2me | Theorems.hex_0c.hex_61.Thm_Gleason_sub_inner_smul_ne_zero
-- name    : Gleason.sub_inner_smul_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:34:57.365723+00:00
-- url     : https://prove2.me/theorems/0c614168-3807-4ea5-b964-93d4fc279021
-- title:
--   Gleason: sub inner smul ne zero
-- statement:
--   Off the pole, `p − ⟪p, s⟫ s` is nonzero.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L100-L107
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L100-L107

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

theorem Gleason.sub_inner_smul_ne_zero (hp : ‖p‖ = 1) (hs : s ∈ northern p) (hsp : s ≠ p) :
    p - ⟪p, s⟫_ℝ • s ≠ 0 := by sorry
