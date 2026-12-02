-- Prove2me | solution 1 for Besicovitch.ediam_diameterThickening_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:07:44.208497+00:00
-- url     : https://prove2.me/submissions/247b7a3b-3604-4f6d-85a3-d71d66f2ff6e

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_c9.hex_14.Def_Besicovitch_Geometry_ConvexEnlargement
public import Theorems.hex_6e.hex_6d.Thm_Besicovitch_diam_diameterThickening_le

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Bornology Set
open Besicovitch
variable {X : Type*} [PseudoMetricSpace X]
namespace Besicovitch
theorem _root_.solution {p : ℝ} (hp : 0 ≤ p) {s : Set X}
    (hs : IsBounded s) :
    Metric.ediam (diameterThickening p s) ≤
      ENNReal.ofReal (2 * p + 1) * Metric.ediam s := by
  have hthickening : IsBounded (diameterThickening p s) := hs.thickening
  rw [← ENNReal.ofReal_toReal hthickening.ediam_ne_top,
    ← ENNReal.ofReal_toReal hs.ediam_ne_top]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * p + 1)]
  exact ENNReal.ofReal_le_ofReal (diam_diameterThickening_le hp s)
end Besicovitch
