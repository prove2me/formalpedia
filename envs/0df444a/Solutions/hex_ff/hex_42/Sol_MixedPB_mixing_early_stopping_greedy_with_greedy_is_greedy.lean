-- Prove2me | solution 1 for MixedPB.mixing_early_stopping_greedy_with_greedy_is_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:30:30.638481+00:00
-- url     : https://prove2.me/submissions/ff39b05f-eaf0-4da8-97c5-c184689bdfdb

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (P₀ Pstar : Finset P) :
    IsGreedyOutcome I .standard B₂ P₀ Pstar ↔
      ∃ T, IsGreedyOutcome I .earlyStopping B₁ P₀ T ∧
        IsGreedyOutcome I .standard B₂ T Pstar := by
  unfold IsGreedyOutcome
  constructor
  · intro h
    induction h with
    | stop S hstop =>
        refine ⟨S, GreedyRun.stop S (fun q hq => lt_of_le_of_lt hB (hstop q hq)), GreedyRun.stop S hstop⟩
    | stop_early S p hv _ _ => cases hv
    | step_standard S T' p _ hmax hrest ih =>
        have hrun : GreedyRun I B₂ .standard S T' := GreedyRun.step_standard S T' p rfl hmax hrest
        have hne : (Finset.univ.filter fun r => r ∉ S).Nonempty :=
          ⟨p, by simp [hmax.1.1]⟩
        obtain ⟨q, hqmem, hqmax⟩ := Finset.exists_max_image _ (fun r => (supporters I r).card) hne
        have hqS : q ∉ S := by simpa using hqmem
        have hqU : MaxSupportUnselected I S q :=
          ⟨hqS, fun r hr => hqmax r (by simpa using hr)⟩
        by_cases hq : B₁ < costSet I S + I.cost q
        · exact ⟨S, GreedyRun.stop_early S q rfl hqU hq, hrun⟩
        · rw [not_lt] at hq
          have hqaff : AffordableAt I B₂ S q := ⟨hqS, hq.trans hB⟩
          have hle := hmax.2 q hqaff
          have hpU : MaxSupportUnselected I S p :=
            ⟨hmax.1.1, fun r hr => (hqU.2 r hr).trans hle⟩
          by_cases hp : costSet I S + I.cost p ≤ B₁
          · obtain ⟨T, h1, h2⟩ := ih
            exact ⟨T, GreedyRun.step_early S T p rfl hpU hp h1, h2⟩
          · rw [not_le] at hp
            exact ⟨S, GreedyRun.stop_early S p rfl hpU hp, hrun⟩
    | step_early S T p hv _ _ _ _ => cases hv
  · rintro ⟨T, h1, h2⟩
    induction h1 with
    | stop S _ => exact h2
    | stop_early S p _ _ _ => exact h2
    | step_standard S T p hv _ _ _ => cases hv
    | step_early S T p _ hmax haff _ ih =>
        exact GreedyRun.step_standard S Pstar p rfl
          ⟨⟨hmax.1, haff.trans hB⟩, fun q hq => hmax.2 q hq.1⟩ (ih h2)
