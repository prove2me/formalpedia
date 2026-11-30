-- Prove2me | Theorems.hex_0d.hex_f8.Thm_Gleason_inner_rot_of_equator
-- name    : Gleason.inner_rot_of_equator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:14:15.146477+00:00
-- url     : https://prove2.me/theorems/0df8b4e3-f91d-4883-a8f0-2d97d2382ea1
-- title:
--   Gleason: inner rot of equator
-- statement:
--   The Gleason construction uses the inner rot of equator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L108-L111
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L108-L111

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1)
include hp
omit hp

theorem Gleason.inner_rot_of_equator {e : EuclideanSpace ℝ (Fin 3)} (he : e ∈ equator p) :
    ⟪e, rot p e⟫_ℝ = 0 := by sorry
