-- Prove2me | solution 1 for P2M_GlobalTheory_TraceCasimir_det_smul_eq__1e45e3724d88
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:47.47839+00:00
-- url     : https://prove2.me/submissions/272523c4-8470-4de9-801f-9ef2e8a4c3fd

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_c9.hex_fb.Thm_GlobalTheory_TraceCasimir_trL_basis_mul_dualD
import Theorems.hex_ec.hex_fd.Thm_GlobalTheory_TraceCasimir_eq_zero_of_trL_basis_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ A)
variable (hnd : ∀ x : A, (∀ y : A, LinearMap.trace ℤ A (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0)
include hnd
namespace GlobalTheory.TraceCasimir
theorem _root_.solution (u : A) : (gram b).det • u = ∑ l, trL (b l * u) • dualD b l := by
  rw [← sub_eq_zero]
  apply eq_zero_of_trL_basis_mul b hnd
  intro k
  simp only [mul_sub, Finset.mul_sum, mul_smul_comm, map_sub, map_sum, map_zsmul, smul_eq_mul,
    trL_basis_mul_dualD, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring
end GlobalTheory.TraceCasimir
