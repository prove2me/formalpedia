-- Prove2me | Theorems.hex_23.hex_54.Thm_Gleason_IsFrameFunction_descent_lt_add
-- name    : Gleason.IsFrameFunction.descent_lt_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:37:07.67272+00:00
-- url     : https://prove2.me/theorems/2354432c-dbb2-5149-bb09-13bf723716be
-- title:
--   Is Frame Function: descent lt add
-- statement:
--   **The approximate basic lemma (CKM §4).** If `f p > sup f − ξ` and `f` is constant on the
--   equator of `p`, then `f s' − ξ < f s` for `s'` on the descent through `s ≠ p`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L181-L198
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L181-L198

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

theorem Gleason.IsFrameFunction.descent_lt_add (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1) {M ξ : ℝ}
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M) (hpξ : M - ξ < f p)
    (hE : ∀ e ∈ equator p, f e = m)
    {s s' : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) (hsp : s ≠ p)
    (hs' : s' ∈ descent p s) : f s' - ξ < f s := by sorry
