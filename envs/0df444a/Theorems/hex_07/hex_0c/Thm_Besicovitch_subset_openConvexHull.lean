-- Prove2me | Theorems.hex_07.hex_0c.Thm_Besicovitch_subset_openConvexHull
-- name    : Besicovitch.subset_openConvexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:04:08.899964+00:00
-- url     : https://prove2.me/theorems/070c11ec-a66a-581d-bb9c-8bd2dd97a0cc
-- title:
--   Besicovitch: subset open Convex Hull
-- statement:
--   An open set is contained in its open convex hull.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L97-L99
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L97-L99

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Besicovitch.subset_openConvexHull {s : Set E} (hs : IsOpen s) :
    s ⊆ openConvexHull s := by sorry
