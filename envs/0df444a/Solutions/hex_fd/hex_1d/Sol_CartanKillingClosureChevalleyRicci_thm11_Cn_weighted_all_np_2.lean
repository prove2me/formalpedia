-- Prove2me | solution 2 for CartanKillingClosureChevalleyRicci.thm11_Cn_weighted_all_np
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:08:35.749701+00:00
-- url     : https://prove2.me/submissions/65407da3-2362-4cf0-a683-a6beadab8f84

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S
import Theorems.hex_63.hex_3e.Thm_CartanKillingClosureChevalleyRicci_horner_pos
import Theorems.hex_f5.hex_f1.Thm_CartanKillingClosureChevalleyRicci_pow_nonneg_int

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (n p : Int) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    let den := 4 * n * (n ^ 2 + p ^ 2 - 2)
    let neg_num := n ^ 3 * p + n * p ^ 3 - 2 * n * p - 4 * n - 2 * p ^ 2 + 6
    0 < den ∧ 0 < neg_num := by
  intro den neg_num
  let a := n - 2
  let b := p - 1
  have ha : 0 ≤ a := by omega
  have hb : 0 ≤ b := by omega
  have hnn : 4 ≤ n ^ 2 := by
    have hsq : 0 ≤ a ^ 2 := pow_nonneg_int ha 2
    have : n ^ 2 = a ^ 2 + 4 * a + 4 := by grind
    omega
  have hpp : 1 ≤ p ^ 2 := by
    have hsq : 0 ≤ b ^ 2 := pow_nonneg_int hb 2
    have : p ^ 2 = b ^ 2 + 2 * b + 1 := by grind
    omega
  have hden : 0 < den := Int.mul_pos (by omega) (by omega)
  have hexp : neg_num = (b + 1) * a ^ 3 + 6 * (b + 1) * a ^ 2
      + (((b + 3) * b + 13) * b + 7) * a + ((2 * b + 4) * b + 6) * b + 2 := by grind
  have ht1 : 0 ≤ (b + 1) * a ^ 3 := Int.mul_nonneg (by omega) (pow_nonneg_int ha 3)
  have ht2 : 0 ≤ 6 * (b + 1) * a ^ 2 := Int.mul_nonneg (by omega) (pow_nonneg_int ha 2)
  have hc3 : 0 < ((b + 3) * b + 13) * b + 7 :=
    horner_pos hb (horner_pos hb (show 0 < b + 3 by omega) (by decide)) (by decide)
  have ht3 : 0 ≤ (((b + 3) * b + 13) * b + 7) * a := Int.mul_nonneg (Int.le_of_lt hc3) ha
  have hc4 : 0 < ((2 * b + 4) * b + 6) * b + 2 :=
    horner_pos hb (horner_pos hb (show 0 < 2 * b + 4 by omega) (by decide)) (by decide)
  exact ⟨hden, by omega⟩
