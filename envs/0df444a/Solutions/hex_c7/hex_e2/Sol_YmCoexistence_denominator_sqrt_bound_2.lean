-- Prove2me | solution 2 for YmCoexistence.denominator_sqrt_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:18:26.438501+00:00
-- url     : https://prove2.me/submissions/9c6dc815-ae89-4b96-aaf4-87d48bda9cf2

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_32.hex_43.Thm_YmCoexistence_mul_le_mul_right_pure

open YmCoexistence

theorem solution (d t : Nat) (h : t ≤ 2 * d) :
    (2 * d - t) * (2 * d - t) ≤ (2 * d) * (2 * d - t) := by
  have hsub : 2 * d - t ≤ 2 * d := Nat.sub_le (2 * d) t
  have _ := h
  exact mul_le_mul_right_pure (2 * d - t) hsub
