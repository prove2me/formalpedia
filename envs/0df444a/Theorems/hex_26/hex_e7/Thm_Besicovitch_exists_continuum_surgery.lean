-- Prove2me | Theorems.hex_26.hex_e7.Thm_Besicovitch_exists_continuum_surgery
-- name    : Besicovitch.exists_continuum_surgery
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:12:55.994392+00:00
-- url     : https://prove2.me/theorems/26e75f24-61a5-538e-bf2b-c05de5384e24
-- title:
--   Besicovitch: exists continuum surgery
-- statement:
--   Countably many disjoint open convex holes can be bypassed without changing a
--   diameter-realizing pair, at a total length cost bounded by their diameters.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L981-L1051
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/ContinuumSurgery.lean#L981-L1051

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

theorem Besicovitch.exists_continuum_surgery [CompleteSpace E] {C : Set E} (hCcompact : IsCompact C)
    (hCconnected : IsConnected C) {x y : E}
    (hxC : x ∈ C) (hyC : y ∈ C)
    (hxy : edist x y = Metric.ediam C) (U : ℕ → Set E)
    (hUopen : ∀ i, IsOpen (U i)) (hUconvex : ∀ i, Convex ℝ (U i))
    (hUbounded : ∀ i, IsBounded (U i))
    (hUdisjoint : Pairwise fun i j ↦ Disjoint (U i) (U j))
    (hsum : (∑' i, Metric.ediam (U i)) < Metric.ediam C) {epsilon : ℝ}
    (hepsilon : 0 < epsilon) :
    ∃ D : Set E,
      IsCompact D ∧ IsConnected D ∧ x ∈ D ∧ y ∈ D ∧
        Metric.ediam D = Metric.ediam C ∧ D ⊆ closure (convexHull ℝ C) ∧
        D \ ⋃ i, U i ⊆ C \ ⋃ i, U i ∧
        μH[1] (D ∩ ⋃ i, U i) ≤ (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon ∧
        μH[1] D ≤ μH[1] C + (∑' i, Metric.ediam (U i)) + ENNReal.ofReal epsilon := by sorry
