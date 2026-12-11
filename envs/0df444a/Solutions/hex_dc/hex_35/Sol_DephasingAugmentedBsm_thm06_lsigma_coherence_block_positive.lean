-- Prove2me | solution 1 for DephasingAugmentedBsm.thm06_lsigma_coherence_block_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:05:24.508683+00:00
-- url     : https://prove2.me/submissions/2646da76-3e2d-4300-9f8e-ddfaf4397c32

import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2
import Theorems.hex_67.hex_1c.Thm_DephasingAugmentedBsm_int_mul_pos

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2

theorem solution (pw D SigN : Int)
    (hpw0 : 0 < pw) (hpw1 : pw < D) (hSig : 2 * D < SigN) :
    0 < 2 * (SigN - D) ∧
    -- Substitute 2*SigN*kap = SigN + 2*D into cleared `3*SigN*D - 2*SigN*kap*D - 2*SigN*pw + 2*D^2`:
    3 * SigN * D - (SigN + 2 * D) * D - 2 * SigN * pw + 2 * D ^ 2 = 2 * SigN * (D - pw) ∧
    0 < 2 * SigN * (D - pw) := by
  refine ⟨by omega, by grind, ?_⟩
  exact int_mul_pos (by omega) (by omega)
