-- Prove2me | solution 2 for NonlinearChoiDegreeD.cubic_n2_bipartition_orthogonality_cert
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:58.191008+00:00
-- url     : https://prove2.me/submissions/f00587e5-7c86-4d84-9203-54c8fcca0635

import Mathlib
import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD
theorem solution :
    let A1 := mat4Bip eHalfV1
    let A2 := mat4Bip eHalfV2
    let G1 := mat4Mul (mat4Trans A1) A1
    let G2 := mat4Mul (mat4Trans A2) A2
    (∀ r c : Fin 4, mat4Mul (mat4Trans A1) A2 r c = 0) ∧
    (∀ r c : Fin 4, mat4Mul A1 (mat4Trans A2) r c = 0) ∧
    (∀ r c : Fin 4, mat4Mul G1 G1 r c = 4 * G1 r c) ∧
    mat4Tr G1 = 4 ∧
    (∀ r c : Fin 4, mat4Mul G2 G2 r c = 4 * G2 r c) ∧
    mat4Tr G2 = 12 := by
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
