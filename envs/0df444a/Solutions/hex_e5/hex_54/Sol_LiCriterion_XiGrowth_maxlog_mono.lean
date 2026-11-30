-- Prove2me | solution 1 for LiCriterion.XiGrowth.maxlog_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:18.568222+00:00
-- url     : https://prove2.me/submissions/4c14d365-4e72-4a16-b51f-6ee42e7dcfa7

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {q : ℝ} (hq : 0 < q) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    max (Real.log (a / q)) 0 ≤ max (Real.log (b / q)) 0 := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · exact max_le_max_right 0 (Real.log_le_log (by positivity) (by gcongr))
end LiCriterion.XiGrowth
