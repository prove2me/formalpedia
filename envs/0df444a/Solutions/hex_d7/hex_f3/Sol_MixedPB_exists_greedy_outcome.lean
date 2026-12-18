-- Prove2me | solution 1 for MixedPB.exists_greedy_outcome
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:25:53.599349+00:00
-- url     : https://prove2.me/submissions/845a0cb1-6259-490b-8de0-4e5f4ad077d5

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace GreedyExist

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem exists_run (I : Instance n P) (B_G : ℝ) :
    ∀ k : ℕ, ∀ S : Finset P, (Finset.univ \ S).card = k →
      ∃ T, GreedyRun I B_G .standard S T := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk
  by_cases hex : ExhaustiveAt I B_G S
  · exact ⟨S, GreedyRun.stop S hex⟩
  · unfold ExhaustiveAt at hex
    push_neg at hex
    set Aff := Finset.univ.filter (fun q => AffordableAt I B_G S q) with hAff
    have hne : Aff.Nonempty := by
      obtain ⟨q, hq, hc⟩ := hex
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hc⟩⟩
    obtain ⟨p, hpA, hpmax⟩ := Finset.exists_max_image Aff (fun q => (supporters I q).card) hne
    have hpaff : AffordableAt I B_G S p := (Finset.mem_filter.1 hpA).2
    have hmax : MaxSupportAffordable I B_G S p :=
      ⟨hpaff, fun q hq => hpmax q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)⟩
    have hcard : (Finset.univ \ insert p S).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or] at hx ⊢
        exact hx.2
      · intro heq
        have hp1 : p ∈ Finset.univ \ S := by simp [hpaff.1]
        rw [← heq] at hp1
        simp at hp1
    obtain ⟨T, hT⟩ := ih _ hcard (insert p S) rfl
    exact ⟨T, GreedyRun.step_standard S T p rfl hmax hT⟩

end GreedyExist
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsGreedyOutcome I .standard B_G P₀ Pstar :=
  MixedPB.GreedyExist.exists_run I B_G _ P₀ rfl
