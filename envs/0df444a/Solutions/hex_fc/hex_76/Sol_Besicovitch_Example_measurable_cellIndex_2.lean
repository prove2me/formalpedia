-- Prove2me | solution 2 for Besicovitch.Example.measurable_cellIndex
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:12.481355+00:00
-- url     : https://prove2.me/submissions/ec8cd512-a2c7-49c7-b52c-534a9dfeb254

module
public import Definitions.hex_ee.hex_d3.Def_Besicovitch_Example_Graph
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.Floor
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Filter Topology
open Besicovitch Besicovitch.Example
theorem solution (n : ℕ) : Measurable (cellIndex n) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cellIndex; first | fun_prop | continuity | measurability | simp_all | aesop)
