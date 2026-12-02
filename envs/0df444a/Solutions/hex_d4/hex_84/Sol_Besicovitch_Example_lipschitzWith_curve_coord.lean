-- Prove2me | solution 1 for Besicovitch.Example.lipschitzWith_curve_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:09:08.538909+00:00
-- url     : https://prove2.me/submissions/30db6721-8ea6-404f-b829-f981bdd9085d

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_bc.hex_b4.Thm_Besicovitch_Example_lipschitzWith_coord

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution {K : ℝ≥0} {f : ℝ → Plane} (hf : LipschitzWith K f)
    (i : Fin 2) : LipschitzWith K fun t ↦ f t i := by
  have := (lipschitzWith_coord i).comp hf
  rwa [one_mul] at this
end Besicovitch.Example
