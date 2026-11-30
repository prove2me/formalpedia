-- Prove2me | solution 1 for GlobalTheory.T.exists_algHom_trace_eq_sum_mul_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:22.632285+00:00
-- url     : https://prove2.me/submissions/0fc4f3af-2971-4e04-b573-60704a42c73e

import Mathlib
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgHomTraceEqSumMultTrace
import Mathlib
import Definitions.hex_57.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgHomTraceEqSumMultTraceStatement
import Theorems.hex_57.hex_75.Thm_GlobalTheory_exists_algHom_trace_eq_sum_mult_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (N : ℕ) (n m : Fin N → ℕ) (d : ℕ), ∑ i, m i * n i = d → ∃ ρ : (Π i, Matrix (Fin (n i)) (Fin (n i)) k) →ₐ[k] Matrix (Fin d) (Fin d) k, ∀ x, (ρ x).trace = ∑ i, (m i : k) * (x i).trace := by
  first | exact @GlobalTheory.exists_algHom_trace_eq_sum_mult_trace | exact GlobalTheory.exists_algHom_trace_eq_sum_mult_trace | (intros; apply GlobalTheory.exists_algHom_trace_eq_sum_mult_trace <;> assumption)
end _root_.GlobalTheory.T
