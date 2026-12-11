-- Prove2me | solution 2 for ParityEntropyCodeV3.concavity_separation_core_n4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:40:43.518456+00:00
-- url     : https://prove2.me/submissions/9c49f0d6-6e2b-4e42-a97d-9bf7fa806335

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n : Nat) (hn : 4 ≤ n) (a b q p : Int)
    (ha : b < a) (hb : 0 < b) (hpq : p < q) :
    (((n : Int) * (a - b)) * (4 * a - b) ≤ (4 * (a - b)) * ((n : Int) * a - b)) ∧
    ((4 * q * (a - b) < (q - p) * (4 * a - b)) ↔ (4 * p * a < (3 * q + p) * b)) ∧
    (p - q < 0) := by
  refine ⟨?_, ?_, by omega⟩
  · have hdiff : (4 * (a - b)) * ((n : Int) * a - b) - ((n : Int) * (a - b)) * (4 * a - b) =
        ((n : Int) - 4) * b * (a - b) := by grind
    have hnn : 0 ≤ ((n : Int) - 4) * b * (a - b) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
    omega
  · constructor <;> intro h <;> grind
