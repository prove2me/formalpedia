-- Prove2me | solution 1 for measurableSet_annLayer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:11:12.134617+00:00
-- url     : https://prove2.me/submissions/bf80e409-9667-401d-9428-5d808c824d9e

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (t : ℝ) : MeasurableSet (annLayer t) :=
  (measurableSet_le measurable_const (measurable_norm.pow_const 2)).inter
    (measurableSet_le (measurable_norm.pow_const 2) measurable_const)
