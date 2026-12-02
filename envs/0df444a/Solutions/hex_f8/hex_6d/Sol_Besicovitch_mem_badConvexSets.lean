-- Prove2me | solution 1 for Besicovitch.mem_badConvexSets
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:05:44.440162+00:00
-- url     : https://prove2.me/submissions/ff06c845-f838-4bdd-a612-0014fc7794f5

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
namespace Besicovitch
theorem _root_.solution {mu : Measure E}
    {F V : Set E} {alpha : ℝ} :
    V ∈ badConvexSets mu F alpha ↔ IsOpen V ∧ Convex ℝ V ∧ (V ∩ F).Nonempty ∧
      ENNReal.ofReal alpha * Metric.ediam V < mu (V \ F) :=
  Iff.rfl
end Besicovitch
