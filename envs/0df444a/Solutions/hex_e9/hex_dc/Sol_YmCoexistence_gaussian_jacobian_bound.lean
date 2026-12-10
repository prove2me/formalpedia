-- Prove2me | solution 1 for YmCoexistence.gaussian_jacobian_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:25:11.910018+00:00
-- url     : https://prove2.me/submissions/2e0f35f0-e8b1-464f-848d-1a729b6a83fa

import Mathlib
import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a b : Nat) (h : b ≤ a) :
    (a + b) * (a + b) * (a + b) ≤ (a + 2 * b) * (a + 2 * b) * a := by
  nlinarith [Nat.zero_le b, Nat.mul_le_mul h h, Nat.zero_le a, Nat.mul_le_mul_left b h, Nat.mul_le_mul (Nat.mul_le_mul h h) h]
