-- Prove2me | solution 1 for GlobalTheory.T.schwartz_taylor_partial_sum_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:12:14.148958+00:00
-- url     : https://prove2.me/submissions/d71f4077-a057-409e-ae25-3272b97f4edf

import Mathlib
import Definitions.hex_ef.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBound
import Mathlib
import Definitions.hex_d2.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTaylorPartialSumDerivBoundStatement
import Theorems.hex_77.hex_af.Thm_GlobalTheory_taylorPoly_iteratedFDeriv_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchwartzMap Filter Topology
open scoped Nat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (ψ : SchwartzMap V ℂ) (A ρ : ℝ), (∀ (j : ℕ) (y : V), ‖iteratedFDeriv ℝ j ψ y‖ ≤ A * ρ ^ j) →
    ∀ (m a : ℕ) (x : V), ‖iteratedFDeriv ℝ a (fun y => ∑ j ∈ Finset.range (m + 1),
      ((j ! : ℝ))⁻¹ • iteratedFDeriv ℝ j ψ 0 (fun _ => y)) x‖ ≤ |A| * |ρ| ^ a * Real.exp (|ρ| * ‖x‖) := by
  first | exact @GlobalTheory.taylorPoly_iteratedFDeriv_le | exact GlobalTheory.taylorPoly_iteratedFDeriv_le | (intros; apply GlobalTheory.taylorPoly_iteratedFDeriv_le <;> assumption)
end _root_.GlobalTheory.T
