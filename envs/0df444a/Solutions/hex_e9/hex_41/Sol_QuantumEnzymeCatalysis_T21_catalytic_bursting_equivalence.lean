-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T21_catalytic_bursting_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:02:32.347996+00:00
-- url     : https://prove2.me/submissions/505a1b89-7c60-4a4c-91fc-803e361810e7

import Mathlib

theorem solution (s k A d y : Int) :
    ((s + k) * (A * A * (A + 2) + (A - 2) * (d * d)) + A * (A * A + A * y + d * d) < 0) ↔
    (A * (A * A + A * y + d * d) < (s + k) * ((2 - A) * (d * d) - A * A * (A + 2))) := by
  constructor <;> intro h <;> nlinarith
