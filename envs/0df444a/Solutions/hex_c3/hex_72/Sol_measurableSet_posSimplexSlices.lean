-- Prove2me | solution 1 for measurableSet_posSimplexSlices
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:02.627667+00:00
-- url     : https://prove2.me/submissions/98755e6c-cd06-45b4-b782-883c9cd6783e

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Theorems.hex_fc.hex_63.Thm_measurableSet_posSimplex
public import Theorems.hex_95.hex_21.Thm_image_posSimplex_funSplitAt

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution {α : Type*} [Fintype α] (i : α) (r : ℝ) :
    MeasurableSet (posSimplexSlices i r) := by
  rw [← image_posSimplex_funSplitAt i r]
  exact (Homeomorph.funSplitAt ℝ i).measurableEmbedding.measurableSet_image'
    (measurableSet_posSimplex α r)
