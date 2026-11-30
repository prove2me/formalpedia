-- Prove2me | Theorems.hex_2b.hex_50.Thm_Gleason_ProjectionPackage_norm_sq_smul_add_smul
-- name    : Gleason.ProjectionPackage.norm_sq_smul_add_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:24.673738+00:00
-- url     : https://prove2.me/theorems/2b506cab-dfd3-4dc1-ba97-2e5525d7f63f
-- title:
--   Projection Package: norm sq smul add smul
-- statement:
--   `‖a x + b y‖² = |a|² + |b|²` for an orthonormal pair.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L388-L398
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L388-L398

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.norm_sq_smul_add_smul {x y : EuclideanSpace ℂ (Fin N)} (hxy : Orthonormal ℂ ![x, y])
    (a b : ℂ) : ‖a • x + b • y‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by sorry
