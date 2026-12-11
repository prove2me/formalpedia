-- Prove2me | solution 1 for ParityEntropyCodeV3.concavity_separation_core_n4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:11:33.733076+00:00
-- url     : https://prove2.me/submissions/f6a6941b-ab56-4e14-a5ac-7e8a27a1ebac

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3
theorem solution (n : Nat) (hn : 4 ≤ n) (a b q p : Int)
    (ha : b < a) (hb : 0 < b) (hpq : p < q) :
    (((n : Int) * (a - b)) * (4 * a - b) ≤ (4 * (a - b)) * ((n : Int) * a - b)) ∧
    ((4 * q * (a - b) < (q - p) * (4 * a - b)) ↔ (4 * p * a < (3 * q + p) * b)) ∧
    (p - q < 0) := by
  have hn' : (4 : Int) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, by omega⟩
  · nlinarith [mul_pos (sub_pos.2 ha) hb, mul_nonneg (sub_nonneg.2 hn') (mul_pos (sub_pos.2 ha) hb).le]
  · constructor <;> intro h <;> nlinarith
