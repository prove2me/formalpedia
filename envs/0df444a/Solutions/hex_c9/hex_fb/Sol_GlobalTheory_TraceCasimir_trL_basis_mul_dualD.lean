-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.trL_basis_mul_dualD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:14.460161+00:00
-- url     : https://prove2.me/submissions/9b98dc27-da3a-467b-9b28-ae26053b06cb

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_c8.hex_14.Thm_GlobalTheory_TraceCasimir_trL_mul_dualD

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
theorem _root_.solution (k l : Fin n) :
    trL (b k * dualD b l) = if k = l then (gram b).det else 0 := by
  rw [trL_mul_dualD]
  calc ∑ m, (gram b).adjugate m l * trL (b k * b m)
      = ∑ m, gram b k m * (gram b).adjugate m l :=
        Finset.sum_congr rfl fun m _ => mul_comm _ _
    _ = (gram b * (gram b).adjugate) k l := (Matrix.mul_apply).symm
    _ = _ := by rw [Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
end GlobalTheory.TraceCasimir
