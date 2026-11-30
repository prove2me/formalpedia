-- Prove2me | Theorems.hex_2a.hex_8b.Thm_Gleason_motion_inner
-- name    : Gleason.motion_inner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:47:03.317823+00:00
-- url     : https://prove2.me/theorems/2a8bb890-e21b-4524-98c2-131b7842fbc3
-- title:
--   Gleason: motion inner
-- statement:
--   The motion always preserves inner products.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L314-L319
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L314-L319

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

theorem Gleason.motion_inner (p e₀ e₁ q x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪motion p e₀ e₁ q x, motion p e₀ e₁ q y⟫_ℝ = ⟪x, y⟫_ℝ := by sorry
