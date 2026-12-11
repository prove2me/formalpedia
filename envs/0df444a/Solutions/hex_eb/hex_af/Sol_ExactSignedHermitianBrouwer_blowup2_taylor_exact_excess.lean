-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.blowup2_taylor_exact_excess
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:06:51.23838+00:00
-- url     : https://prove2.me/submissions/de9f64c8-f061-4a75-9128-27b5e9b9007e

import Theorems.hex_86.hex_f5.Thm_ExactSignedHermitianBrouwer_general_b_blowup_taylor_excess

open ExactSignedHermitianBrouwer

theorem solution (q : Int) :
    let n_q := q * q * q + 1
    let r_q := q * q - q + 1
    let N := 2 * n_q
    let K := N - r_q
    2 * (K * (N - 1) + r_q * (2 * q * q + 1)) =
      N * (N - 1) + K * (K + 1) + 3 * q * (q - 1) * r_q := by
  have h := general_b_blowup_taylor_excess q 2
  dsimp only at h ⊢
  have h1 : (2 : Int) * q * q + 2 - 1 = 2 * q * q + 1 := by omega
  have h2 : (2 : Int) * 2 - 1 = 3 := by omega
  rw [h1, h2] at h
  exact h
