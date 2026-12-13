-- Prove2me | solution 2 for QuantumSpreadPT.thm6_minkowski_gram_turan_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:04.193551+00:00
-- url     : https://prove2.me/submissions/56fb86c1-f474-4280-b245-ec780198204b

import Mathlib
import Definitions.hex_bd.hex_ac.Def_QuantumSpreadPhaseTransitionCore_9RJV71

open QuantumSpreadPT QuantumSpreadPT.ZG QuantumSpreadPT.ZQ
theorem solution :
    checkGramNegEigenspace 3 = true ∧
    checkGramNegEigenspace 4 = true ∧
    checkGramNegEigenspace 6 = true ∧
    (3 - 1 > 1 ∧ 4 - 1 > 2 ∧ 6 - 1 > 4) := by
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
