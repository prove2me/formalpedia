-- Prove2me | Theorems.hex_36.hex_9c.Thm_Gleason_IsFrameFunction_four_point
-- name    : Gleason.IsFrameFunction.four_point
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:18:49.077126+00:00
-- url     : https://prove2.me/theorems/369c41bf-ea65-55e6-b2fa-a590a645d738
-- title:
--   Is Frame Function: four point
-- statement:
--   **P3, the four-point identity.** If `s ⟂ t` and `s' ⟂ t'` are two orthonormal pairs on one
--   great circle — all four orthogonal to a unit vector `w` — then `f s + f t = f s' + f t'`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L215-L221
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L215-L221

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason
open Gleason.IsFrameFunction
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ} {W : ℝ}

theorem Gleason.IsFrameFunction.four_point (hf : IsFrameFunction ℝ f W) {w s t s' t' : EuclideanSpace ℝ (Fin 3)}
    (hw : ‖w‖ = 1) (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hs' : ‖s'‖ = 1) (ht' : ‖t'‖ = 1)
    (hsw : ⟪s, w⟫_ℝ = 0) (htw : ⟪t, w⟫_ℝ = 0) (hs'w : ⟪s', w⟫_ℝ = 0) (ht'w : ⟪t', w⟫_ℝ = 0)
    (hst : ⟪s, t⟫_ℝ = 0) (hs't' : ⟪s', t'⟫_ℝ = 0) : f s + f t = f s' + f t' := by sorry
