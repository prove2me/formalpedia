-- Prove2me | solution 1 for StrassenSpectrumObstruction.intSpectralPoint_pow
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:43:06.638869+00:00
-- url     : https://prove2.me/submissions/1bf65a4a-0d13-4020-86d9-9992bbf556f2

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {S : Type} {R : StrassenSemiring S}
    (φ : IntSpectralPoint R) (s : S) :
    ∀ n : Nat, φ.eval (semiringPow R s n) = (φ.eval s) ^ n
  | 0 => by simp [semiringPow, φ.eval_one]
  | k + 1 => by
      simp only [semiringPow, Int.pow_succ]
      rw [φ.eval_mul, solution φ s k, Int.mul_comm]
