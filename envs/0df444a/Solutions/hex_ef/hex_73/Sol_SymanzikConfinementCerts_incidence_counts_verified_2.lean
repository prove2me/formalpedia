-- Prove2me | solution 2 for SymanzikConfinementCerts.incidence_counts_verified
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.596389+00:00
-- url     : https://prove2.me/submissions/e408120e-59bf-4a5a-832a-a5153c6ece17

import Mathlib
import Definitions.hex_f8.hex_b4.Def_SymanzikConfinementCerts_8SYSQ0

open SymanzikConfinementCerts
theorem solution :
    -- d = 3: N_P = 4, N_R = 12; d = 4: N_P = 6, N_R = 18; exact double-counting 6*d*(d-1) = d*N_R
    (2 * (3 - 1) == 4) && (6 * (3 - 1) == 12) &&
    (2 * (4 - 1) == 6) && (6 * (4 - 1) == 18) &&
    (6 * 3 * 2 == 3 * 12) && (6 * 4 * 3 == 4 * 18) = true := by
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
