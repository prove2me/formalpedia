-- Prove2me | Theorems.hex_1b.hex_33.Thm_Gleason_IsQuadraticLike_neg
-- name    : Gleason.IsQuadraticLike.neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:25:47.993269+00:00
-- url     : https://prove2.me/theorems/1b332093-e72e-544b-aaaa-4b39f48ff851
-- title:
--   Is Quadratic Like: neg
-- statement:
--   `q (−v) = q v`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L190-L192
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L190-L192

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

theorem Gleason.IsQuadraticLike.neg (v : EuclideanSpace ℂ (Fin N)) : q (-v) = q v := by sorry
