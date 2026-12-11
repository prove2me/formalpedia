-- Prove2me | solution 1 for Airr_911T00.mul_le_mul_both
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:45:13.702089+00:00
-- url     : https://prove2.me/submissions/36a2675a-9f45-4cc5-8897-3ed5a6d615ee

import Mathlib.Tactic

theorem solution {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := Nat.mul_le_mul h1 h2
