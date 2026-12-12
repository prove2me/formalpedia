-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm11_Cn_weighted_all_np
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:20:32.67841+00:00
-- url     : https://prove2.me/submissions/e10df9bc-0430-49bb-9470-90be827be7ca

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3
theorem solution (n p : Int) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    let den := 4 * n * (n ^ 2 + p ^ 2 - 2)
    let neg_num := n ^ 3 * p + n * p ^ 3 - 2 * n * p - 4 * n - 2 * p ^ 2 + 6
    0 < den ∧ 0 < neg_num := by
  intro den neg_num
  obtain ⟨a, rfl⟩ : ∃ a : Int, n = a + 2 := ⟨n - 2, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b : Int, p = b + 1 := ⟨p - 1, by ring⟩
  have ha : 0 ≤ a := by linarith
  have hb : 0 ≤ b := by linarith
  constructor
  · show 0 < 4 * (a+2) * ((a+2) ^ 2 + (b+1) ^ 2 - 2)
    have : 0 < (a+2) ^ 2 + (b+1) ^ 2 - 2 := by nlinarith
    positivity
  · show 0 < (a+2) ^ 3 * (b+1) + (a+2) * (b+1) ^ 3 - 2 * (a+2) * (b+1) - 4 * (a+2) - 2 * (b+1) ^ 2 + 6
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha ha) hb, mul_nonneg (mul_nonneg ha hb) hb, mul_nonneg (mul_nonneg hb hb) hb, mul_nonneg (mul_nonneg ha ha) ha, mul_nonneg ha ha, mul_nonneg hb hb, mul_nonneg (mul_nonneg (mul_nonneg ha ha) hb) hb, mul_nonneg (mul_nonneg ha ha) (mul_nonneg ha hb), mul_nonneg (mul_nonneg hb hb) (mul_nonneg ha hb)]
