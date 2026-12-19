-- Prove2me | solution 1 for MixedPB.bos_funds_project_mes_cannot
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:34:05.212071+00:00
-- url     : https://prove2.me/submissions/2528da46-9d7d-49cd-9e86-c72fef0297e0

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB
namespace BOSvsMES

/-- Three voters, budget 3; a single project (cost 6/5) approved by voter 0 only. -/
noncomputable def inst : Instance 3 (Fin 1) where
  budget := 3
  approvals := ![{0}, ∅, ∅]
  cost := fun _ => 6 / 5
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; norm_num
  support_nonempty := by intro p; fin_cases p; decide

lemma sup (p : Fin 1) : supporters inst p = {0} := by
  fin_cases p; simp only [supporters, inst]; decide

lemma c (p : Fin 1) : inst.cost p = 6 / 5 := rfl

lemma eqb : (fun _ : Fin 3 => inst.budget / ((3 : ℕ) : ℝ)) = fun _ => 1 := by
  funext i; simp [inst]

lemma mes_outcome {Q : Finset (Fin 1)}
    (h : IsCostMESOutcome inst ∅ (fun _ => 1) Q) : Q = ∅ := by
  obtain ⟨s, hrun, _, hQ⟩ := h
  cases hrun with
  | refl => exact hQ.symm
  | step _ _ _ p ρ hsel =>
    exfalso
    have := hsel.1.2
    rw [SupporterFunds, sup, Finset.sum_singleton, c] at this
    norm_num at this

lemma mes_exists : IsCostMESOutcome inst ∅ (fun _ => 1) ∅ := by
  refine ⟨⟨∅, fun _ => 1⟩, MESRun.refl _, fun p _ => ?_, rfl⟩
  rw [SupporterFunds, sup, Finset.sum_singleton, c]; norm_num

lemma bos_aff : BOSAffordable inst (fun _ => 1) 0 (5 / 6) 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [sup, Finset.sum_singleton, c]; norm_num

lemma ratio (b : Fin 3 → ℝ) (hb : b 0 = 1) (α ρ : ℝ) (h : BOSAffordable inst b 0 α ρ) :
    6 / 5 ≤ ρ / α := by
  obtain ⟨hα, _, _, he⟩ := h
  rw [sup, Finset.sum_singleton, c, hb] at he
  have h1 := min_le_left (1 : ℝ) (α * ρ * (6 / 5))
  have h2 := min_le_right (1 : ℝ) (α * ρ * (6 / 5))
  have hρ : 1 ≤ ρ := by nlinarith
  rw [le_div_iff₀ hα]; nlinarith

lemma all_fin1 (S : Finset (Fin 1)) (h : (0 : Fin 1) ∈ S) : S = Finset.univ := by
  ext p; fin_cases p; simp [h]

lemma bos_outcome {bf : Fin 3 → ℝ} {Q : Finset (Fin 1)}
    (h : BOSRun inst 3 (fun _ => 1) ∅ bf Q) : Q = {0} := by
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex 0 (by simp); simp [costSet, c] at this; norm_num at this
    · have := hnone 0 ⟨by simp, by simp [costSet, c]; norm_num⟩ 0 (by rw [sup]; simp)
      norm_num at this
  | step _ _ _ _ p α ρ haff hbos hmin hrest =>
    have hp : p = 0 := Subsingleton.elim _ _
    subst hp
    cases hrest with
    | stop => rfl
    | step _ _ _ _ q _ _ haff' =>
      exfalso
      have hq : q = 0 := Subsingleton.elim _ _
      subst hq
      exact haff'.1 (by simp)

lemma bos_exists : ∃ bf, BOSRun inst 3 (fun _ => 1) ∅ bf {0} := by
  have hstop : BOSRun inst 3 (bosUpdate inst (fun _ => 1) 0 1) {0}
      (bosUpdate inst (fun _ => 1) 0 1) {0} := by
    refine BOSRun.stop _ _ (Or.inl ?_)
    intro p hp; exact absurd (by fin_cases p; simp) hp
  refine ⟨_, BOSRun.step _ ∅ _ {0} 0 (5 / 6) 1 ⟨by simp, by simp [costSet, c]; norm_num⟩
    bos_aff ?_ (by simpa using hstop)⟩
  intro q α' ρ' _ hb
  have hq : q = 0 := Subsingleton.elim _ _
  subst hq
  have := ratio _ rfl α' ρ' hb
  norm_num; linarith

end BOSvsMES
end MixedPB

open MixedPB MixedPB.BOSvsMES in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q) ∧
      (∀ Q, IsCostMESOutcome I ∅ (fun _ => I.budget / n) Q → Q = ∅) ∧
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      (∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q → Q = Finset.univ) := by
  have hB : inst.budget = 3 := rfl
  refine ⟨3, 1, inst, ⟨∅, ?_⟩, fun Q h => ?_, ⟨{0}, ?_⟩, fun Q h => ?_⟩
  · rw [eqb]; exact mes_exists
  · rw [eqb] at h; exact mes_outcome h
  · rw [eqb, hB]; exact bos_exists
  · rw [eqb, hB] at h
    obtain ⟨bf, h⟩ := h
    rw [bos_outcome h]; decide
