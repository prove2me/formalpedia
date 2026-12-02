-- Prove2me | Theorems.hex_09.hex_d0.Thm_Besicovitch_isOpen_openConvexHull
-- name    : Besicovitch.isOpen_openConvexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:05:32.450192+00:00
-- url     : https://prove2.me/theorems/09d0be9b-ab8c-5e21-acaa-d4216a83ffb9
-- title:
--   Besicovitch: is Open open Convex Hull
-- statement:
--   The open convex hull is open.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L88-L89
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L88-L89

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

theorem Besicovitch.isOpen_openConvexHull (s : Set E) : IsOpen (openConvexHull s) := by sorry
