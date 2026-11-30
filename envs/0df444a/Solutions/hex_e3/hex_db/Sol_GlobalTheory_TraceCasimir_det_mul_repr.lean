-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.det_mul_repr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:30.122125+00:00
-- url     : https://prove2.me/submissions/408010c8-8bdd-408b-af6e-58a4db159e27

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_c9.hex_fb.Thm_GlobalTheory_TraceCasimir_trL_basis_mul_dualD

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
namespace GlobalTheory.TraceCasimir
theorem _root_.solution (u : A) (k : Fin n) :
    (gram b).det * b.repr u k = trL (u * dualD b k) := by
  conv_rhs => rw [← b.sum_repr u]
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_zsmul, trL_basis_mul_dualD, smul_eq_mul]
  simp [mul_comm]
end GlobalTheory.TraceCasimir
