-- Prove2me | Theorems.hex_20.hex_d4.Thm_Gleason_norm_motion
-- name    : Gleason.norm_motion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:16:17.224876+00:00
-- url     : https://prove2.me/theorems/20d42dfe-ab75-488b-9654-65f9db9330a1
-- title:
--   Gleason: norm motion
-- statement:
--   The Gleason construction uses the norm motion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L321-L324
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L321-L324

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
variable {p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.norm_motion (p e₀ e₁ q : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) : ‖motion p e₀ e₁ q x‖ = 1 := by sorry
