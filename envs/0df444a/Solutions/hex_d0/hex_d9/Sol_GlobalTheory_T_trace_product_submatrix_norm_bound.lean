-- Prove2me | solution 1 for GlobalTheory.T.trace_product_submatrix_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:31:00.65684+00:00
-- url     : https://prove2.me/submissions/cfea25aa-5187-4ec1-b0f8-f35e858137ef

import Mathlib
import Definitions.hex_28.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBound
import Mathlib
import Definitions.hex_bc.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtConst
import Definitions.hex_03.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceProductSubmatrixNormBoundStatement
import Theorems.hex_fa.hex_17.Thm_GlobalTheory_trace_mul_submatrix_norm_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.MatDeriv
open scoped Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {m : ℕ} (k : Fin (m + 1)) (P : Matrix (Fin k) (Fin k) ℂ) (X : Matrix (Fin m) (Fin m) ℂ) (b g : ℝ), 0 ≤ b → 0 ≤ g → (∀ y, ‖P *ᵥ y‖ ≤ b * ‖y‖) → (∀ x, ‖X *ᵥ x‖ ≤ g * ‖x‖) → ‖(P * X.submatrix (Fin.castLE (Nat.le_of_lt_succ k.isLt)) (Fin.castLE (Nat.le_of_lt_succ k.isLt))).trace‖ ≤ m * (b * g) := by
  first | exact @GlobalTheory.trace_mul_submatrix_norm_le | exact GlobalTheory.trace_mul_submatrix_norm_le | (intros; apply GlobalTheory.trace_mul_submatrix_norm_le <;> assumption)
end _root_.GlobalTheory.T
