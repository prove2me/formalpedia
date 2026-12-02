-- Prove2me | Theorems.hex_19.hex_6b.Thm_Besicovitch_subset_diameterThickening_of_inter_nonempty
-- name    : Besicovitch.subset_diameterThickening_of_inter_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:47.205066+00:00
-- url     : https://prove2.me/theorems/196bcd5e-dfbc-5f36-8159-3fad78f184e5
-- title:
--   Besicovitch: subset diameter Thickening of inter nonempty
-- statement:
--   A bounded set meeting `s` lies in the `p`-diameter thickening of `s` when its diameter is
--   smaller than the thickening radius.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L68-L75
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Geometry/ConvexEnlargement.lean#L68-L75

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
variable {X : Type*} [PseudoMetricSpace X]

theorem Besicovitch.subset_diameterThickening_of_inter_nonempty
    {u s : Set X} {p : ℝ}
    (hu : IsBounded u) (hus : (u ∩ s).Nonempty)
    (hdiam : Metric.diam u < p * Metric.diam s) : u ⊆ diameterThickening p s := by sorry
