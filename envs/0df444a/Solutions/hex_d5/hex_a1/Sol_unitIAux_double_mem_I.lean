-- Prove2me | solution 1 for unitIAux.double_mem_I
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:08:53.771077+00:00
-- url     : https://prove2.me/submissions/7f1abb44-adf6-4292-825b-a5bd16405197

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
import Definitions.hex_5d.hex_ce.Def_Lean4_unit_interval_aux

set_option autoImplicit true
open scoped unitInterval
open unitIAux
namespace unitIAux
theorem _root_.solution {t : I} (ht : ↑t ≤ (2⁻¹ : ℝ)) : 2 * (t : ℝ) ∈ I := by
  constructor
  exact mul_nonneg zero_le_two t.2.1
  calc 2 * (t : ℝ)
      _ ≤ 2 * 2⁻¹ := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ = 1 := by norm_num
end unitIAux
