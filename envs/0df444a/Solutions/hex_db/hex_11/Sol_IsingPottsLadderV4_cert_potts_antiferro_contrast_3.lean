-- Prove2me | solution 3 for IsingPottsLadderV4.cert_potts_antiferro_contrast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:09.935773+00:00
-- url     : https://prove2.me/submissions/6bbb6f10-449d-4caf-b0e9-db581431cfd7

import Mathlib
import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4
theorem solution :
    qLt ⟨1, 2, by decide⟩ ⟨9, 11, by decide⟩ ∧
    qLt ⟨9, 21, by decide⟩ ⟨1, 2, by decide⟩ ∧
    qLt ⟨9, 31, by decide⟩ ⟨1, 3, by decide⟩ ∧
    qLt ⟨9, 41, by decide⟩ ⟨1, 4, by decide⟩ := by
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
