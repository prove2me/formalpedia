-- Prove2me | solution 1 for measurableSet_posSimplex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:39:12.714238+00:00
-- url     : https://prove2.me/submissions/961acf07-ad38-4ee5-823b-b61e689e5c29

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (α : Type*) [Fintype α] (r : ℝ) :
    MeasurableSet (posSimplex α r) := by
  have hsum : Measurable (fun x : α → ℝ => ∑ i, x i) := by fun_prop
  change MeasurableSet ({x : α → ℝ | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i ≤ r})
  have h := (MeasurableSet.iInter fun i => measurableSet_le
    (measurable_const : Measurable fun _ : α → ℝ => (0 : ℝ))
    (measurable_pi_apply i)).inter
      (measurableSet_le hsum (measurable_const : Measurable fun _ : α → ℝ => r))
  convert h using 1
  ext x
  simp
