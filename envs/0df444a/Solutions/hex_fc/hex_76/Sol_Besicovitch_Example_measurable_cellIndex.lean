-- Prove2me | solution 1 for Besicovitch.Example.measurable_cellIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:55.095984+00:00
-- url     : https://prove2.me/submissions/7f015752-4bf8-4132-b85b-de3a2ebbd749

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
namespace Besicovitch.Example
theorem _root_.solution (n : ℕ) : Measurable (cellIndex n) :=
  Measurable.comp Int.measurable_floor (measurable_id.div_const _)
end Besicovitch.Example
