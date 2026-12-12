-- Prove2me | solution 1 for QuditBH.traceless_dim_pow_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:00:07.625957+00:00
-- url     : https://prove2.me/submissions/5461b8ae-64f7-4295-b1c2-e09124328d2d

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3
import Theorems.hex_43.hex_be.Thm_QuditBH_traceless_dim_ge_three

open QuditBH

theorem solution (K k d : Nat) (hK : 2 <= K) (hkd : k <= d) :
    (K * K - 1) ^ k <= (K * K - 1) ^ d := by
  have h1 : 1 <= K * K - 1 := by
    have h3 := traceless_dim_ge_three K hK
    omega
  exact Nat.pow_le_pow_right h1 hkd
