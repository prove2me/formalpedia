-- Prove2me | solution 1 for two_pi_ne_zero_complex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:32:31.702007+00:00
-- url     : https://prove2.me/submissions/ea792ed5-58af-4881-a13b-20f27cd9569d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution : (2 * π : ℂ) ≠ 0 := by
  have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
