-- Prove2me | solution 1 for DephasingAugmentedBsm.thm11_thermal_qubit_unconditional_positivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:06:49.221902+00:00
-- url     : https://prove2.me/submissions/261738ad-6913-421f-b206-0e15889edbc9

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_7d.hex_46.Thm_DephasingAugmentedBsm_int_mul_nonneg
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (P G D : Int)
    (hD : 0 < D) (hP0 : 0 < P) (hP1 : P < D) (hG : 0 ≤ G) :
    0 < -qubitSecularHom P G 0 D := by
  have hrew : -qubitSecularHom P G 0 D =
      G * G * (2 * P + D) + 2 * G * (D - P) * (D + 2 * P) + 2 * P * D * (D - P) := by
    unfold qubitSecularHom; grind
  have h1 : 0 ≤ G * G * (2 * P + D) := int_mul_nonneg (int_mul_nonneg hG hG) (by omega)
  have h2 : 0 ≤ 2 * G * (D - P) * (D + 2 * P) :=
    int_mul_nonneg (int_mul_nonneg (by omega) (by omega)) (by omega)
  have h3 : 0 < 2 * P * D * (D - P) :=
    int_mul_pos (int_mul_pos (by omega) hD) (by omega)
  omega
