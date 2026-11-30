-- Prove2me | Theorems.hex_19.hex_63.Thm_Gleason_IsFrameFunction_descent_le
-- name    : Gleason.IsFrameFunction.descent_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:36:35.794326+00:00
-- url     : https://prove2.me/theorems/1963b601-5545-4a0b-8588-8a7e2a3affd0
-- title:
--   Is Frame Function: descent le
-- statement:
--   **The basic lemma (CKM §4).** If `f p = sup f` and `f` is constant on the equator of `p`,
--   then `f s' ≤ f s` for every `s ≠ p` in the northern hemisphere and every `s'` on the descent
--   through `s`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L161-L177
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L161-L177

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
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W m : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.IsFrameFunction.descent_le (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) (hE : ∀ e ∈ equator p, f e = m)
    {s s' : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) (hsp : s ≠ p)
    (hs' : s' ∈ descent p s) : f s' ≤ f s := by sorry
