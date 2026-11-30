-- Prove2me | Theorems.hex_42.hex_f7.Thm_Gleason_IsFrameFunction_smul
-- name    : Gleason.IsFrameFunction.smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:48:11.440634+00:00
-- url     : https://prove2.me/theorems/42f77078-0f7d-44f2-80e4-d13b808716da
-- title:
--   Is Frame Function: smul
-- statement:
--   The Is Frame Function construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L172-L174
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L172-L174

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

theorem Gleason.IsFrameFunction.smul (hf : IsFrameFunction 𝕜 f W) (c : ℝ) :
    IsFrameFunction 𝕜 (fun s => c * f s) (c * W) := by sorry
