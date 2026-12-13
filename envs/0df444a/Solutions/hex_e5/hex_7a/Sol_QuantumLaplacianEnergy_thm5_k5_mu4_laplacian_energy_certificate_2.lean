-- Prove2me | solution 2 for QuantumLaplacianEnergy.thm5_k5_mu4_laplacian_energy_certificate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:14.288406+00:00
-- url     : https://prove2.me/submissions/5fdace20-94d5-4486-b72e-442d6a46cd6c

import Mathlib
import Definitions.hex_d5.hex_06.Def_QuantumLaplacianEnergyCore_8DDSZ5

open QuantumLaplacianEnergy QuantumLaplacianEnergy.ZGauss
theorem solution :
    checkK5mu4 = true := by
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
