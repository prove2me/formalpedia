-- Prove2me | solution 1 for AnonPricingLarge.limiting_revenue_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:47:53.843215+00:00
-- url     : https://prove2.me/submissions/da80f12e-a85e-480a-973f-ccff02000aee

import Theorems.hex_aa.hex_f8.Thm_AnonPricingLarge_single_unit_lower
import Theorems.hex_12.hex_5b.Thm_AnonPricingLarge_single_unit_upper
import Theorems.hex_32.hex_82.Thm_AnonPricingLarge_single_unit_revenue_enclosure
import Theorems.hex_6a.hex_76.Thm_AnonPricingLarge_multi_unit_bound
open AnonPricingLarge
theorem solution : (∀ k : ℕ, 1 ≤ k → rho k ≤ rho 1) ∧ rho 1 = ENNReal.ofReal V1 := by
  refine ⟨?_,le_antisymm single_unit_upper single_unit_lower⟩
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | h
  · rfl
  · apply (multi_unit_bound k (by omega)).trans
    exact (ENNReal.ofReal_le_ofReal (by linarith [single_unit_revenue_enclosure.1] : 2.47 ≤ V1)).trans single_unit_lower
