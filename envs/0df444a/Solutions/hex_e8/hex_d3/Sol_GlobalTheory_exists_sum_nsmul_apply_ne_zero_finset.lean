-- Prove2me | solution 1 for GlobalTheory.exists_sum_nsmul_apply_ne_zero_finset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T22:56:40.900025+00:00
-- url     : https://prove2.me/submissions/5a5d8502-a706-470c-abe8-6b9389dd04f0

import Mathlib
import Definitions.hex_c0.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfEvalGridEqZeroOfTotalDegreeLe
import Theorems.hex_90.hex_ca.Thm_GlobalTheory_exists_nsmul_add_apply_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MvPolynomial
variable {ι κ V : Type*} [Fintype ι] [AddCommGroup V] {W : ι → Type*}
  [∀ j, AddCommGroup (W j)]
namespace GlobalTheory
theorem _root_.solution [∀ j, IsAddTorsionFree (W j)]
    (l : ∀ j, V →+ W j) (s : κ → V) (t : Finset κ) :
    ∃ c : κ → ℕ, (∀ k, c k ≤ Fintype.card ι) ∧
      ∀ j, (∃ k ∈ t, l j (s k) ≠ 0) → l j (∑ k ∈ t, c k • s k) ≠ 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun _ => Nat.zero_le _, fun j ⟨k, hk, _⟩ => absurd hk (by simp)⟩
  | insert a t ha ih =>
    obtain ⟨c, hc, hl⟩ := ih
    obtain ⟨n, hn, hln⟩ := exists_nsmul_add_apply_ne_zero l (∑ k ∈ t, c k • s k) (s a)
    refine ⟨Function.update c a n, fun k => ?_, fun j ⟨k, hk, hjk⟩ => ?_⟩
    · by_cases hk : k = a
      · subst hk; simpa using hn
      · simpa [hk] using hc k
    · rw [Finset.sum_insert ha, Function.update_self,
        Finset.sum_congr rfl (g := fun k => c k • s k) fun k hk => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hk ha)]]
      apply hln
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact Or.inr hjk
      · exact Or.inl (hl j ⟨k, hk, hjk⟩)
end GlobalTheory
