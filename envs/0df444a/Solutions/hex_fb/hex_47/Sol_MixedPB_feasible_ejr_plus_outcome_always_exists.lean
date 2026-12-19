-- Prove2me | solution 1 for MixedPB.feasible_ejr_plus_outcome_always_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:08:21.231295+00:00
-- url     : https://prove2.me/submissions/63d083e8-9b74-47ee-b88f-570469068a21

import Theorems.hex_1c.hex_92.Thm_MixedPB_exists_mes_outcome
import Theorems.hex_ae.hex_00.Thm_MixedPB_mes_satisfies_ejr_plus
import Theorems.hex_9e.hex_52.Thm_MixedPB_mes_run_cost_equals_spending
import Theorems.hex_10.hex_fb.Thm_MixedPB_ejr_plus_represents_voters_with_project_within_share

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (hα : 0 ≤ α) :
    ∃ W : Finset P, costSet I W ≤ α * I.budget ∧ EJRPlus I α W ∧
      ∀ i, ∀ q ∈ I.approvals i, I.cost q ≤ α * I.budget / n → (I.approvals i ∩ W).Nonempty := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hb : ∀ i : Fin n, (0 : ℝ) ≤ α * I.budget / n :=
    fun _ => div_nonneg (mul_nonneg hα I.budget_pos.le) hn.le
  obtain ⟨W, hW⟩ := exists_mes_outcome I I.cost I.cost_pos ∅ _ hb
  have hejr : EJRPlus I α W := mes_satisfies_ejr_plus I α hα W hW
  have hc := (mes_run_cost_equals_spending I I.cost).2 ∅ _ W hb hW
  have hsum : ∑ _i : Fin n, α * I.budget / n = α * I.budget := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨W, ?_, hejr, (ejr_plus_represents_voters_with_project_within_share I α W hejr).1⟩
  rw [hsum] at hc; simpa [costSet] using hc
