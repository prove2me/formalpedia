-- Prove2me | solution 1 for PauliWeylQuantumRicci.int_mul_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-09T17:39:26.384607+00:00
-- url     : https://prove2.me/submissions/53be1f3d-cf74-4592-8b28-4cd2fee4ed86

import Mathlib.Data.Int.Order.Basic

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Int.mul_nonneg ha hb
