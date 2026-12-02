-- Prove2me | solution 1 for Besicovitch.Example.clm_apply_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:14.048992+00:00
-- url     : https://prove2.me/submissions/010117f2-961f-4bd5-a0b9-eaea17ee9ebe

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
public import Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
public import Theorems.hex_17.hex_0c.Thm_Besicovitch_Example_graphMap_apply_one
public import Theorems.hex_d7.hex_ae.Thm_Besicovitch_Example_graphMap_apply_zero
attribute [local simp] Besicovitch.Example.graphMap_apply_one
attribute [local simp] Besicovitch.Example.graphMap_apply_zero



set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open Besicovitch Besicovitch.Example
namespace Besicovitch.Example
theorem _root_.solution (A : ℝ →L[ℝ] ℝ) (z : ℝ) : A z = z * A 1 := by
  simpa using A.map_smul z 1
end Besicovitch.Example
