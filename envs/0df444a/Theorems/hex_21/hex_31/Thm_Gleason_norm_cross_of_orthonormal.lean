-- Prove2me | Theorems.hex_21.hex_31.Thm_Gleason_norm_cross_of_orthonormal
-- name    : Gleason.norm_cross_of_orthonormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:08:38.449877+00:00
-- url     : https://prove2.me/theorems/21310382-0ae4-4e55-9d52-b33c38f9d757
-- title:
--   Gleason: norm cross of orthonormal
-- statement:
--   The cross product of an orthonormal pair is a unit vector.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L79-L86
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L79-L86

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

theorem Gleason.norm_cross_of_orthonormal {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) : ‖cross x y‖ = 1 := by sorry
