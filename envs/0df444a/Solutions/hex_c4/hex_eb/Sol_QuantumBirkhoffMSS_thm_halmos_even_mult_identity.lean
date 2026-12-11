-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_halmos_even_mult_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:41:13.992535+00:00
-- url     : https://prove2.me/submissions/71dd45aa-83a3-475c-9a38-000f29c98236

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (a b : Int) :
    (2 * a + 2 * b) * (2 * a + 2 * b) - 2 * (2 * (a * a) + 2 * (b * b)) = 8 * (a * b) := by
  have hf : 2 * a + 2 * b = 2 * (a + b) := by omega
  rw [hf]
  have t1 : (2 * (a + b)) * (2 * (a + b)) = 4 * ((a + b) * (a + b)) := by
    generalize hs : (a + b) = s
    rw [Int.mul_assoc 2 s (2 * s), Int.mul_comm s (2 * s), Int.mul_assoc 2 s s,
        ← Int.mul_assoc 2 2 (s * s)]; rfl
  have t2 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm b a]; omega
  rw [t1, t2]; omega
