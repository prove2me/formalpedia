-- Prove2me | solution 1 for Convexity.StdSimplex.coordinateMeasure_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:55:50.671788+00:00
-- url     : https://prove2.me/submissions/197a9ab5-448c-43c6-a6ac-36c38ac6f61f

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Theorems.hex_64.hex_9d.Thm_Convexity_StdSimplex_coordinateMeasure_apply
public import Theorems.hex_a3.hex_5e.Thm_Convexity_StdSimplex_range_coordinates
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex



set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution [Nonempty ι] :
    coordinateMeasure (Set.univ : Set (StdSimplex ℝ ι)) =
      1 / (Nat.factorial (Fintype.card ι - 1) : ENNReal) := by
  rw [coordinateMeasure_apply, Set.image_univ, range_coordinates, stdSimplexMeasure_stdSimplex]
end Convexity.StdSimplex
