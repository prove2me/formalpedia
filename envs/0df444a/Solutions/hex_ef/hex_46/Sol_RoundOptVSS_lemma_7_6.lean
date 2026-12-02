-- Prove2me | solution 1 for RoundOptVSS.lemma_7_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T22:50:52.450953+00:00
-- url     : https://prove2.me/submissions/4cc23b90-0a5c-49c8-85f1-cd9b7322ed6c

import Mathlib
import Definitions.hex_53.hex_be.Def_RoundOptVSS_WSSDecoder

section
namespace RoundOptVSS

theorem chk_lemma_7_6 {𝔽 𝔼 : Type} [Field 𝔽] [Fintype 𝔽] [Field 𝔼] [Algebra 𝔽 𝔼]
    (W : WSSParams 𝔽) (Γ : WSSTranscript 𝔽 𝔼 W.n W.t W.h) (key : Label W.n W.t → ICKey 𝔼)
    (τ : WSSOpening 𝔼 W.n W.t W.h) (k : Assignment 𝔼 W.n) :
    (Dec W Γ key τ k = none ↔ Reject W Γ k) ∧
    ∀ (key' : Label W.n W.t → ICKey 𝔼) (τ' : WSSOpening 𝔼 W.n W.t W.h),
      (Dec W Γ key τ k = none ↔ Dec W Γ key' τ' k = none) := by
  have h : ∀ (key : Label W.n W.t → ICKey 𝔼) (τ : WSSOpening 𝔼 W.n W.t W.h),
      (Dec W Γ key τ k = none ↔ Reject W Γ k) := by
    intro key τ
    unfold Dec
    by_cases hr : Reject W Γ k <;> simp [hr]
  exact ⟨h key τ, fun key' τ' => (h key τ).trans (h key' τ').symm⟩

end RoundOptVSS
end

theorem solution : type_of% @RoundOptVSS.chk_lemma_7_6 := @RoundOptVSS.chk_lemma_7_6
