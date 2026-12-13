-- Prove2me | solution 2 for measurableSet_posSimplex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:10.116994+00:00
-- url     : https://prove2.me/submissions/8ae4221d-90f3-4037-bbb0-ed78721740b1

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
theorem solution (α : Type*) [Fintype α] (r : ℝ) :
    MeasurableSet (posSimplex α r) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold posSimplex; first | fun_prop | continuity | measurability | simp_all | aesop)
