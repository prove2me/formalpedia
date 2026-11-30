-- Prove2me | Theorems.hex_01.hex_69.Thm_Gleason_IsFrameFunction_eq_latitude_of_normalised
-- name    : Gleason.IsFrameFunction.eq_latitude_of_normalised
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:30.007775+00:00
-- url     : https://prove2.me/theorems/0169248e-20f3-4939-a719-36607eceffe4
-- title:
--   Is Frame Function: eq latitude of normalised
-- statement:
--   **The simple-frame-function theorem, normalised (CKM §5).** A frame function with
--   `f p = 1 = sup f` and `f = 0` on the equator of `p` is the latitude: `f s = ⟪p, s⟫²`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L403-L524
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L403-L524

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

theorem Gleason.IsFrameFunction.eq_latitude_of_normalised (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1) (hfp : f p = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1) (hE : ∀ e ∈ equator p, f e = 0) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 → f s = latitude p s := by sorry
