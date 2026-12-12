-- Prove2me | solution 2 for ModPHammingCapacity.zwNorm_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:54:28.376137+00:00
-- url     : https://prove2.me/submissions/0617f8d3-5dbe-4df8-a27f-d04e64192a57

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_2e.hex_7b.Thm_ModPHammingCapacity_zwNorm_mul

open ModPHammingCapacity

theorem solution (z : Int × Int) : ∀ k : Nat, zwNorm (zwPow z k) = (zwNorm z) ^ k
  | 0 => by simp [zwPow, zwNorm]
  | k + 1 => by
      simp only [zwPow, zwNorm_mul, solution z k, Int.pow_succ]
