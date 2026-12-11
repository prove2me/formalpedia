-- Prove2me | solution 1 for DephasingAugmentedBsm.thm10_thermal_qubit_anti_zeno_dip_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:06:32.223084+00:00
-- url     : https://prove2.me/submissions/173fbc89-7ebc-452a-b6ad-0a65dfdaeaac

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (P G D : Int) :
    -- With K = D, scale all vars by 2 so K/D_2 = 1/2:
    qubitSecularHom (2 * P) (2 * G) D (2 * D) = 16 * G * P * (2 * P - D - G) := by
  unfold qubitSecularHom; grind
