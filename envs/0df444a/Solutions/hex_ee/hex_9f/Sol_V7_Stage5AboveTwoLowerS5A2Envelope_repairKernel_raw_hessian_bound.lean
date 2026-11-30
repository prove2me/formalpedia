-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.repairKernel_raw_hessian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:51:25.521216+00:00
-- url     : https://prove2.me/submissions/0a5644dd-0bf5-4fe4-81ad-62d314b32984

import Definitions.hex_9f.hex_32.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryEquivariance
import Definitions.hex_97.hex_41.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_Construction
import Theorems.hex_c0.hex_1d.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_kernelHessian_quadratic_bound
import Theorems.hex_57.hex_d1.Thm_V7_Stage5AboveTwoLower_S5ARepair_one_lt_repairTheta
import Theorems.hex_75.hex_83.Thm_V7_Stage5AboveTwoLower_S5ARepair_two_mul_repairTheta_lt_kernelR0
import Theorems.hex_8f.hex_57.Thm_V7_Stage5AboveTwoLower_two_lt_kernelR0


set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} {d : ℕ}
    (hp : 2 < p) (hd : 2 ≤ d) :
    ∀ x e,
      pairing e ((repairKernel p d).hessian x e) ≤
        4 * repairTheta p d * (kernelR0 p d - 1) *
          (lpNorm (kernelR0 p d) x) ^ (2 * repairTheta p d - 2) *
          (lpNorm (kernelR0 p d) e) ^ (2 : ℕ) := by
  intro x e
  exact kernelHessian_quadratic_bound (two_lt_kernelR0 hp hd)
    (one_lt_repairTheta hp hd) (two_mul_repairTheta_lt_kernelR0 hp hd) x e
end V7.Stage5AboveTwoLowerS5A2Envelope
