-- Prove2me | Theorems.hex_0d.hex_56.Thm_Gleason_IsQuadraticLike_polar_symm
-- name    : Gleason.IsQuadraticLike.polar_symm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:25:54.451016+00:00
-- url     : https://prove2.me/theorems/0d565b86-659c-4c53-b353-8b1a41448749
-- title:
--   Is Quadratic Like: polar symm
-- statement:
--   `polar` is symmetric: `q (v − u) = q (−(u − v)) = q (u − v)`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L195-L197
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L195-L197

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq

theorem Gleason.IsQuadraticLike.polar_symm (u v : EuclideanSpace ℂ (Fin N)) : polar q u v = polar q v u := by sorry
