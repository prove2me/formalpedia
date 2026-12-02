-- Prove2me | Theorems.hex_16.hex_40.Thm_IsCompact_exists_edist_eq_ediam
-- name    : IsCompact.exists_edist_eq_ediam
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:53.156007+00:00
-- url     : https://prove2.me/theorems/1640e87c-3d95-510d-8dd4-dc39244f2cd8
-- title:
--   Is Compact: exists edist eq ediam
-- statement:
--   A nonempty compact set in a metric space contains two points realizing its extended diameter.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L34-L46
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L34-L46

module
public import Definitions.hex_c0.hex_ee.Def_Besicovitch_Geometry_CompactConvexHull
public import Definitions.hex_2c.hex_c5.Def_Besicovitch_Rectifiability_Continuum
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Convex.Hull
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
public import Definitions.hex_e0.hex_a0.Def_Besicovitch_Rectifiability_HoleMerging
public import Mathlib.Topology.MetricSpace.Closeds
public import Definitions.hex_c3.hex_1c.Def_Besicovitch_Rectifiability_ContinuumSurgery
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory Topology
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem IsCompact.exists_edist_eq_ediam {X : Type*} [MetricSpace X] {C : Set X}
    (hC : IsCompact C) (hCne : C.Nonempty) :
    ∃ x ∈ C, ∃ y ∈ C, edist x y = Metric.ediam C := by sorry
