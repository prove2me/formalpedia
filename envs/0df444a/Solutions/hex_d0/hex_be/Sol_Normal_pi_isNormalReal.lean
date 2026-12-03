-- Prove2me | solution 1 for Normal.pi_isNormalReal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T22:08:04.587344+00:00
-- url     : https://prove2.me/submissions/68af6eaa-d0b3-4690-afc0-3f64b7093440
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5a.hex_c0.Thm_Normal_isNormalReal_of_simpleNormal_pow
import Theorems.hex_99.hex_f4.Thm_pi_normality_conjecture

theorem solution (b : ℕ) (hb : 2 ≤ b) : Normal.IsNormalReal b Real.pi := by
  apply Normal.isNormalReal_of_simpleNormal_pow Real.pi Real.pi_pos.le b hb
  intro k d hd
  have hB : 2 ≤ b ^ (k + 1) := hb.trans (Nat.le_self_pow (Nat.succ_ne_zero k) b)
  exact pi_normality_conjecture (b ^ (k + 1)) hB d hd
