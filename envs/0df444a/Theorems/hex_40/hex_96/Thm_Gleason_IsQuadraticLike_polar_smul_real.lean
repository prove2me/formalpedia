-- Prove2me | Theorems.hex_40.hex_96.Thm_Gleason_IsQuadraticLike_polar_smul_real
-- name    : Gleason.IsQuadraticLike.polar_smul_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:14:40.462799+00:00
-- url     : https://prove2.me/theorems/4096d5d9-95dd-437c-852c-2a993fab5e02
-- title:
--   Is Quadratic Like: polar smul real
-- statement:
--   **Real homogeneity of `polar` in the first slot.** Additivity alone gives `ℚ`-homogeneity;
--   the upgrade to `ℝ` is `additive_bounded_linear`, whose local bound is `0 ≤ q ≤ ‖·‖²`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L243-L267
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L243-L267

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

theorem Gleason.IsQuadraticLike.polar_smul_real (t : ℝ) (u v : EuclideanSpace ℂ (Fin N)) :
    polar q (((t : ℝ) : ℂ) • u) v = t * polar q u v := by sorry
