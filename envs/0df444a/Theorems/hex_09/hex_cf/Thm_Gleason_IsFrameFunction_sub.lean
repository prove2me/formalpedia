-- Prove2me | Theorems.hex_09.hex_cf.Thm_Gleason_IsFrameFunction_sub
-- name    : Gleason.IsFrameFunction.sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:49:00.61099+00:00
-- url     : https://prove2.me/theorems/09cf92c4-50d5-4f62-a2ba-e6fb1a1b8703
-- title:
--   Is Frame Function: sub
-- statement:
--   The Is Frame Function construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L179-L181
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L179-L181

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

theorem Gleason.IsFrameFunction.sub (hf : IsFrameFunction 𝕜 f W) (hg : IsFrameFunction 𝕜 g W') :
    IsFrameFunction 𝕜 (fun s => f s - g s) (W - W') := by sorry
