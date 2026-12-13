-- Prove2me | solution 2 for QuantumWassersteinQEC.code_422_stabilizer_commutativity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:25.199181+00:00
-- url     : https://prove2.me/submissions/fd1c3c81-0fa1-4966-bed6-b5ab034a681a

import Mathlib
import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt
theorem solution :
    sympInner 4 15 0 0 15 = 0 ∧
    (List.range 16).all (fun x =>
      (List.range 16).all (fun z =>
        if pauliWeight 4 x z == 1 then
          (sympInner 4 x z 15 0 == 1) || (sympInner 4 x z 0 15 == 1)
        else true)) = true := by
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
