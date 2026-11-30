-- Prove2me | solution 1 for unitIAux.double_pos_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:48.07393+00:00
-- url     : https://prove2.me/submissions/af0ccde5-6b85-4d7b-b3f3-812bc87912b1

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux

set_option autoImplicit true
open scoped unitInterval
open unitIAux
namespace unitIAux
theorem _root_.solution {T : I} (hT₀ : 0 < T) : 0 < (2 * T : ℝ) :=
  mul_pos two_pos hT₀
end unitIAux
