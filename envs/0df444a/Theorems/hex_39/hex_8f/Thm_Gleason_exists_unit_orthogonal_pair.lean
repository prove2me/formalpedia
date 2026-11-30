-- Prove2me | Theorems.hex_39.hex_8f.Thm_Gleason_exists_unit_orthogonal_pair
-- name    : Gleason.exists_unit_orthogonal_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:47:20.226527+00:00
-- url     : https://prove2.me/theorems/398f5b51-e5c4-479b-85ac-80a3075969c4
-- title:
--   Gleason: exists unit orthogonal pair
-- statement:
--   In `ℝ³` there is a unit vector orthogonal to any two given vectors.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L117-L136
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L117-L136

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

theorem Gleason.exists_unit_orthogonal_pair (s t : EuclideanSpace ℝ (Fin 3)) :
    ∃ w : EuclideanSpace ℝ (Fin 3), ‖w‖ = 1 ∧ ⟪s, w⟫_ℝ = 0 ∧ ⟪t, w⟫_ℝ = 0 := by sorry
