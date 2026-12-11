-- Prove2me | solution 1 for ModPHammingCapacity.zwNorm_pow
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T22:22:52.937194+00:00
-- url     : https://prove2.me/submissions/bd15adfc-2559-4dcf-bbd5-c3f49008ebe9

import Mathlib
import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
open ModPHammingCapacity

theorem solution (z : Int × Int) : ∀ k : Nat, zwNorm (zwPow z k) = (zwNorm z) ^ k := by
  intro k
  induction k with
  | zero => simp [zwPow, zwNorm]
  | succ k ih =>
    rw [pow_succ, ← ih]
    simp only [zwPow, zwNorm, zwMul]
    ring
