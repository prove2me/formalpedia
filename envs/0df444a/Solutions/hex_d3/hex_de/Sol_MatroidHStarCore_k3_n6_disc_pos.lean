-- Prove2me | solution 1 for MatroidHStarCore.k3_n6_disc_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:34:32.622826+00:00
-- url     : https://prove2.me/submissions/6ecd5a2c-2838-4202-86bb-8731e02ad8af

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W
import Theorems.hex_c1.hex_7a.Thm_MatroidHStarCore_int_sq_nonneg
import Theorems.hex_bd.hex_8e.Thm_MatroidHStarCore_k3_n6_disc_identity

open MatroidHStarCore

theorem solution (lam : Int) : 24 ≤ (14 - lam) ^ 2 - 4 * (34 - 4 * lam) := by
  rw [k3_n6_disc_identity]
  have hsq : 0 ≤ (lam - 6) ^ 2 := by
    have : (lam - 6) ^ 2 = (lam - 6) * (lam - 6) := by simp [Int.pow_succ]
    rw [this]; exact int_sq_nonneg (lam - 6)
  omega
