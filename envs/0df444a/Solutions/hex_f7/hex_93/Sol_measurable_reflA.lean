-- Prove2me | solution 1 for measurable_reflA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:22.176181+00:00
-- url     : https://prove2.me/submissions/ed928733-13d9-4cab-b67b-c7589c71c001

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
theorem _root_.solution (ρ : ℝ) : Measurable (reflA ρ) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (Complex.continuous_conj.measurable.neg) measurable_const
