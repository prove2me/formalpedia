-- Prove2me | Theorems.hex_32.hex_a4.Thm_Gleason_real_inner_eq_dotProduct
-- name    : Gleason.real_inner_eq_dotProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:09:18.204576+00:00
-- url     : https://prove2.me/theorems/32a44b4d-3fb1-4e2b-923f-9aa9b982fec8
-- title:
--   Gleason: real inner eq dot Product
-- statement:
--   The real inner product of `EuclideanSpace ℝ (Fin 3)` is the dot product.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L58-L59
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L58-L59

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

theorem Gleason.real_inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, y⟫_ℝ = ⇑x ⬝ᵥ ⇑y := by sorry
