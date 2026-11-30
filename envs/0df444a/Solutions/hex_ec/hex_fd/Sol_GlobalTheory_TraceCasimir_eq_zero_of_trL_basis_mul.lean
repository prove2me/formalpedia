-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.eq_zero_of_trL_basis_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:55.40214+00:00
-- url     : https://prove2.me/submissions/7354135f-56bb-475f-9aad-3a71b1a71f8e

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_65.hex_e2.Thm_GlobalTheory_TraceCasimir_trL_comm
import Theorems.hex_52.hex_82.Thm_GlobalTheory_TraceCasimir_eq_zero_of_trL_mul_basis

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
theorem _root_.solution (v : A) (hv : ∀ k, trL (b k * v) = 0) : v = 0 :=
  eq_zero_of_trL_mul_basis b hnd v fun k => by rw [trL_comm]; exact hv k
end GlobalTheory.TraceCasimir
