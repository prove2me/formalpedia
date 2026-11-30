-- Prove2me | solution 1 for unitIAux.interp_left_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:59.078376+00:00
-- url     : https://prove2.me/submissions/216379db-d0cc-4838-b830-f12c415b12f9

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux

set_option autoImplicit true
open scoped unitInterval
open unitIAux
namespace unitIAux
theorem _root_.solution (T : I) {a b : I} (hab : a ≤ b) : (σ T : ℝ) * ↑a + ↑T ≤ (σ T : ℝ) * ↑b + ↑T := by
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mp hab) (σ T).2.1) (T : ℝ)
end unitIAux
