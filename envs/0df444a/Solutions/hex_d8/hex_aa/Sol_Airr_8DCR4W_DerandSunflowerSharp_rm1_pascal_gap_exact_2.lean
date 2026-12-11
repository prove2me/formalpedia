-- Prove2me | solution 2 for Airr_8DCR4W.DerandSunflowerSharp.rm1_pascal_gap_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:36:58.327994+00:00
-- url     : https://prove2.me/submissions/215fb57e-f894-4029-b0db-4bc4b4533480

import Definitions.hex_cb.hex_6c.Def_DerandSunflowerSharp_8DCR4W
import Theorems.hex_a0.hex_3a.Thm_Airr_8DCR4W_DerandSunflowerSharp_binom_one_right
import Theorems.hex_c2.hex_31.Thm_Airr_8DCR4W_DerandSunflowerSharp_odd_krawtchouk_pascal_gap

open Airr_8DCR4W.DerandSunflowerSharp Airr_8DCR4W.DerandSunflowerSharp.RatQ Airr_8DCR4W DerandSunflowerSharp RatQ

theorem solution (m : Nat) :
    2 * sumBinom (2 ^ m - 1) 1 = sumBinom (2 ^ m) 1 + (2 ^ m - 1) ∧
    binom (2 ^ m - 1) 1 = 2 ^ m - 1 := by
  have hpow : 2 ^ m ≥ 1 := Nat.one_le_pow m 2 (by omega)
  have hgap := odd_krawtchouk_pascal_gap (2 ^ m - 1) 1
  have hsub : 2 ^ m - 1 + 1 = 2 ^ m := by omega
  rw [hsub, binom_one_right] at hgap
  exact ⟨hgap, binom_one_right (2 ^ m - 1)⟩
