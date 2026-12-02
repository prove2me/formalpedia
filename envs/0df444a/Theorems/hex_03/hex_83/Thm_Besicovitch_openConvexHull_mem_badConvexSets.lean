-- Prove2me | Theorems.hex_03.hex_83.Thm_Besicovitch_openConvexHull_mem_badConvexSets
-- name    : Besicovitch.openConvexHull_mem_badConvexSets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:07:52.870296+00:00
-- url     : https://prove2.me/theorems/0383078d-3c6f-5c25-8e4e-de2e0c6ff76e
-- title:
--   Besicovitch: open Convex Hull mem bad Convex Sets
-- statement:
--   A BPC witness becomes bad after replacing it by its open convex hull and lowering the
--   coefficient.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L87-L103
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/BadConvexSets.lean#L87-L103

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Definitions.hex_f3.hex_d2.Def_Besicovitch_Rectifiability_Selection
public import Definitions.hex_1f.hex_bb.Def_Besicovitch_Rectifiability_BadConvexSets
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem Besicovitch.openConvexHull_mem_badConvexSets {mu : Measure E}
    {F U : Set E}
    {alpha tau : ℝ} (halpha_tau : alpha ≤ tau) (hU_open : IsOpen U)
    (hUF : (U ∩ F).Nonempty)
    (hleakage : ENNReal.ofReal tau * Metric.ediam U < mu (U \ F)) :
    openConvexHull U ∈ badConvexSets mu F alpha := by sorry
