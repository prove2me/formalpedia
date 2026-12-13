-- Prove2me | solution 3 for IsingPottsLadderV4.cert_ladder_benchmark_x2_y3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:06.346735+00:00
-- url     : https://prove2.me/submissions/971d883a-a18c-4df3-82be-0e54d6948c2e

import Mathlib
import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4
theorem solution :
    pEvenHom 2 1 3 1 9 = -72 ∧
    pEvenHom 2 1 3 1 3 = -24 ∧
    pEvenHom 2 1 3 1 15 = -48 ∧
    pEvenHom 2 1 3 1 27 = 216 := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
