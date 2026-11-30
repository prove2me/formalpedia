-- Prove2me | Theorems.hex_0a.hex_06.Thm_Gleason_bddBelow_sphere
-- name    : Gleason.bddBelow_sphere
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:08:55.483262+00:00
-- url     : https://prove2.me/theorems/0a06d989-fe11-40d1-b32f-d871b0689a32
-- title:
--   Gleason: bdd Below sphere
-- statement:
--   The Gleason construction uses the bdd Below sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L293-L297
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L293-L297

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

theorem Gleason.bddBelow_sphere {m : ℝ} (hm : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → m ≤ f u) :
    BddBelow (f '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by sorry
