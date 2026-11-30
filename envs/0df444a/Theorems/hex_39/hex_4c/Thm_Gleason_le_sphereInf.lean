-- Prove2me | Theorems.hex_39.hex_4c.Thm_Gleason_le_sphereInf
-- name    : Gleason.le_sphereInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:22:27.407878+00:00
-- url     : https://prove2.me/theorems/394c2e14-9d3a-410c-a80a-4c07bed76160
-- title:
--   Gleason: le sphere Inf
-- statement:
--   The Gleason construction uses the le sphere Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L313-L317
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L313-L317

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
variable {f : EuclideanSpace ℝ (Fin 3) → ℝ}

theorem Gleason.le_sphereInf {m : ℝ} (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    m ≤ sphereInf f := by sorry
