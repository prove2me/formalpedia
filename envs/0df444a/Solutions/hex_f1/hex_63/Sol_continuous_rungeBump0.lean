-- Prove2me | solution 1 for continuous_rungeBump0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:31.899132+00:00
-- url     : https://prove2.me/submissions/ae81922e-b186-43c0-a8c2-918d2b2763d8

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (ρ1 : ℝ) : Continuous (rungeBump0 ρ1) :=
  Real.smoothTransition.continuous.comp (by fun_prop)
