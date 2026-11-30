-- Prove2me | Theorems.hex_35.hex_1d.Thm_Gleason_IsFrameFunction_const
-- name    : Gleason.IsFrameFunction.const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:05:24.331414+00:00
-- url     : https://prove2.me/theorems/351d6712-e25d-4ddd-9d66-18d1d506ec67
-- title:
--   Is Frame Function: const
-- statement:
--   **P1.** Constants are frame functions, with weight `n · c`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L165-L166
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L165-L166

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
variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} {f g : EuclideanSpace 𝕜 (Fin n) → ℝ} {W W' : ℝ}

theorem Gleason.IsFrameFunction.const (c : ℝ) : IsFrameFunction 𝕜 (fun _ : EuclideanSpace 𝕜 (Fin n) => c) (n * c) := by sorry
