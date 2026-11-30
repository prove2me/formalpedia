-- Prove2me | Theorems.hex_45.hex_97.Thm_Gleason_IsFrameFunction_le_weight_of_nonneg
-- name    : Gleason.IsFrameFunction.le_weight_of_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:53:56.316234+00:00
-- url     : https://prove2.me/theorems/45976e94-6d0d-4856-86f4-5f974af29aeb
-- title:
--   Is Frame Function: le weight of nonneg
-- statement:
--   A nonnegative frame function is at most its weight on the sphere.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L251-L258
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L251-L258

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

theorem Gleason.IsFrameFunction.le_weight_of_nonneg (hf : IsFrameFunction ℝ f W)
    (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : f s ≤ W := by sorry
