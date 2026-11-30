-- Prove2me | solution 1 for volume_posSimplex_toReal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:22:06.237817+00:00
-- url     : https://prove2.me/submissions/ed5ab4fd-e825-4e22-8d5e-9e8b59b95cba

module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_e4.hex_98.Def_StdSimplexMeasure_PositiveSimplex_Basic
public import Theorems.hex_1a.hex_39.Thm_volume_posSimplex

set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section
theorem _root_.solution (α : Type*) [Fintype α] (r : ℝ) (hr : 0 ≤ r) :
    (volume (posSimplex α r)).toReal =
      r ^ Fintype.card α / Nat.factorial (Fintype.card α) := by
  rw [volume_posSimplex α r hr]
  simp [ENNReal.toReal_div, ENNReal.toReal_ofReal hr]
