-- Prove2me | solution 1 for LiCriterion.XiGrowth.term_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:07:13.394219+00:00
-- url     : https://prove2.me/submissions/572ad636-5206-4172-ba8e-9f37c559517d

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
theorem _root_.solution {a M q : ℝ} (ha : 0 ≤ a) (haM : a ≤ M) (hq : 0 < q) :
    a * Real.log (a / q) ≤ M * max (Real.log (M / q)) 0 := by
  have hM : 0 ≤ M := le_trans ha haM
  have hmaxnn : 0 ≤ max (Real.log (M / q)) 0 := le_max_right _ _
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp [mul_nonneg hM hmaxnn]
  rcases le_or_gt (Real.log (a / q)) 0 with hlog | hlog
  · have : a * Real.log (a / q) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha hlog
    exact le_trans this (mul_nonneg hM hmaxnn)
  · have hle : Real.log (a / q) ≤ Real.log (M / q) :=
      Real.log_le_log (by positivity) (by gcongr)
    calc a * Real.log (a / q) ≤ M * Real.log (a / q) :=
          mul_le_mul_of_nonneg_right haM hlog.le
      _ ≤ M * Real.log (M / q) := mul_le_mul_of_nonneg_left hle hM
      _ ≤ M * max (Real.log (M / q)) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hM
end LiCriterion.XiGrowth
