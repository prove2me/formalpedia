-- Prove2me | Theorems.hex_1b.hex_21.Thm_Gleason_orthonormal_cross
-- name    : Gleason.orthonormal_cross
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:09:02.064986+00:00
-- url     : https://prove2.me/theorems/1b21ea71-c9e8-42e5-9663-069d9acbdf6c
-- title:
--   Gleason: orthonormal cross
-- statement:
--   An orthonormal pair extends to a frame by its cross product.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L111-L114
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L111-L114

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

theorem Gleason.orthonormal_cross {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) : Orthonormal ℝ ![x, y, cross x y] := by sorry
