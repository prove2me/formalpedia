-- Prove2me | solution 2 for SpectralSidonCore.sym3_F5_noncomm_witness_size_12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.032932+00:00
-- url     : https://prove2.me/submissions/23e2b5ff-40cc-4bdc-9f0d-55b2e983a8db

import Mathlib
import Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS

open SpectralSidonCore
theorem solution :
    allPairsDistinctSym3 5
      [[0, 0, 2, 3, 4, 2], [0, 0, 3, 1, 0, 0], [0, 3, 4, 1, 4, 1], [0, 4, 2, 0, 4, 0],
       [1, 0, 2, 0, 1, 2], [1, 2, 3, 1, 3, 4], [2, 1, 1, 4, 0, 3], [2, 1, 4, 3, 3, 2],
       [2, 2, 3, 1, 1, 0], [4, 0, 1, 4, 4, 3], [4, 1, 2, 1, 4, 3], [4, 4, 0, 1, 0, 1]] = true := by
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
