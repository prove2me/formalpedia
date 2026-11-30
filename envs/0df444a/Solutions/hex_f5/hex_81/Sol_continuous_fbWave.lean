-- Prove2me | solution 1 for continuous_fbWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:45:21.915935+00:00
-- url     : https://prove2.me/submissions/03711884-0f1d-48d4-ba03-7e26508fff68

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_c3.hex_eb.Thm_contDiff_herglotzWave

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (n : ℤ) : Continuous (fbWave k n) :=
  (contDiff_herglotzWave k _).continuous
