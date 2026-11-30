-- Prove2me | solution 1 for Convexity.StdSimplex.integral_coordinateMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:18:12.502131+00:00
-- url     : https://prove2.me/submissions/f94e3d6f-696b-46eb-95ea-df038f2bd013

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Theorems.hex_6b.hex_ef.Thm_Convexity_StdSimplex_measurePreserving_coordinates
public import Theorems.hex_bd.hex_6d.Thm_Convexity_StdSimplex_measurableEmbedding_coordinates


set_option autoImplicit true
@[expose] public section
open MeasureTheory MeasureTheory.Measure
open scoped Classical
public section
noncomputable section
open Convexity Convexity.StdSimplex
variable {ι : Type*} [Fintype ι]
namespace Convexity.StdSimplex
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (ι → ℝ) → E) :
    ∫ s, f (coordinates s) ∂(coordinateMeasure (ι := ι)) =
      ∫ u in coordinateSet ℝ ι, f u ∂stdSimplexMeasure :=
  measurePreserving_coordinates.integral_comp measurableEmbedding_coordinates f
end Convexity.StdSimplex
