-- Prove2me | Theorems.hex_33.hex_02.Thm_Gleason_inner_cross_right
-- name    : Gleason.inner_cross_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:08:38.408243+00:00
-- url     : https://prove2.me/theorems/33028af2-1cc0-4d9f-a671-eb94203a0812
-- title:
--   Gleason: inner cross right
-- statement:
--   The Gleason construction uses the inner cross right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L70-L71
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L70-L71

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

theorem Gleason.inner_cross_right (x y : EuclideanSpace ℝ (Fin 3)) : ⟪y, cross x y⟫_ℝ = 0 := by sorry
