-- Prove2me | Theorems.hex_3a.hex_07.Thm_Gleason_IsQuadraticLike_polar_add_left
-- name    : Gleason.IsQuadraticLike.polar_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:25:57.225325+00:00
-- url     : https://prove2.me/theorems/3a07589e-8ce9-57b4-8adc-07fd7b2c43fb
-- title:
--   Is Quadratic Like: polar add left
-- statement:
--   **Additivity of `polar` in the first slot.** The halving identity at `(u, w)` and at
--   `(u + w, 0)` share a right-hand side.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L234-L239
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L234-L239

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

theorem Gleason.IsQuadraticLike.polar_add_left (u w v : EuclideanSpace ℂ (Fin N)) :
    polar q (u + w) v = polar q u v + polar q w v := by sorry
