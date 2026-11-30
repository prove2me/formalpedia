-- Prove2me | Theorems.hex_2f.hex_b2.Thm_Gleason_le_sphereSup
-- name    : Gleason.le_sphereSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:27:21.223229+00:00
-- url     : https://prove2.me/theorems/2fb29330-c080-450f-8a6e-d508cf4f7993
-- title:
--   Gleason: le sphere Sup
-- statement:
--   The Gleason construction uses the le sphere Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L299-L301
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L299-L301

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

theorem Gleason.le_sphereSup {M : ℝ} (hM : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ M)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ‖s‖ = 1) : f s ≤ sphereSup f := by sorry
