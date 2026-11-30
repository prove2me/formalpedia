-- Prove2me | solution 1 for Formalism.NOK.powMemSpanPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:03:01.24195+00:00
-- url     : https://prove2.me/submissions/0bcfdd35-6efa-4cb3-9357-f929dd88a062

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_89.hex_17.Def_Formalism_GaussValuationBounds_GaussValueContraction_TruncationExponentBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : PowContent := by
  intro A _ a X p N M z c hN hp hz
  obtain ⟨α, β, rfl⟩ := Ideal.mem_span_pair.mp hp
  obtain ⟨q, hqd⟩ : ∃ q, q = (M + N - 1) / N := ⟨_, rfl⟩
  rw [← hqd] at hz
  have hq : M ≤ N * q := by
    have h1 := Nat.div_add_mod (M + N - 1) N
    have h2 := Nat.mod_lt (M + N - 1) (by omega : 0 < N)
    rw [← hqd] at h1
    generalize N * q = w at h1 ⊢
    omega
  rw [add_pow]
  refine Ideal.sum_mem _ fun i _ => ?_
  by_cases hci : c ≤ i
  · have hmem : (α * a) ^ i ∈ Ideal.span {a ^ c, X ^ M} := by
      rw [show (α * a) ^ i = (α ^ i * a ^ (i - c)) * a ^ c by
        rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hci]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hmem)
  · have hle : M ≤ N * (z - i) := le_trans hq (Nat.mul_le_mul_left _ (by omega))
    have hmem : (β * X ^ N) ^ (z - i) ∈ Ideal.span {a ^ c, X ^ M} := by
      rw [show (β * X ^ N) ^ (z - i) = (β ^ (z - i) * X ^ (N * (z - i) - M)) * X ^ M by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ hmem)
end Formalism.NOK
