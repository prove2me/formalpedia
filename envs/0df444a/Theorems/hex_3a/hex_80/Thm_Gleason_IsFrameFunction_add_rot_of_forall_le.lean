-- Prove2me | Theorems.hex_3a.hex_80.Thm_Gleason_IsFrameFunction_add_rot_of_forall_le
-- name    : Gleason.IsFrameFunction.add_rot_of_forall_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:07:51.136364+00:00
-- url     : https://prove2.me/theorems/3a80e4b8-c1ba-46e8-a23b-73aef0dd487a
-- title:
--   Is Frame Function: add rot of forall le
-- statement:
--   **The pole identity at a maximum.** If `f` attains its supremum at `p`, then
--   `f s + f (rot p s) = (W − f p) + (3 f p − W) ⟪p, s⟫²` for every unit `s`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L217-L235
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/General.lean#L217-L235

module
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
public import Definitions.hex_fe.hex_37.Def_GleasonFinite_Gleason_General
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

theorem Gleason.IsFrameFunction.add_rot_of_forall_le (hf : IsFrameFunction ℝ f W) (hp : ‖p‖ = 1)
    (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ f p) :
    ∀ s : EuclideanSpace ℝ (Fin 3), ‖s‖ = 1 →
      f s + f (rot p s) = (W - f p) + (3 * f p - W) * latitude p s := by sorry
