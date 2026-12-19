-- Prove2me | solution 1 for MixedPB.bos_outcome_need_not_be_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:49:38.907551+00:00
-- url     : https://prove2.me/submissions/d955ef39-a190-47ed-b01f-ec2aca3c1933

import Theorems.hex_c8.hex_c5.Thm_MixedPB_exists_bos_outcome
set_option autoImplicit false
open MixedPB

namespace BOSNonExhAux

noncomputable def I0 : Instance 3 (Fin 2) where
  budget := 3
  approvals := ![{0}, ∅, {0, 1}]
  cost := ![2, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters I0 0 = {0, 2} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters I0 1 = {2} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma c0 : I0.cost 0 = 2 := rfl
lemma c1 : I0.cost 1 = 1 := rfl
lemma hB : I0.budget = 3 := rfl

noncomputable def b0 : Fin 3 → ℝ := fun _ => I0.budget / (3 : ℕ)
lemma b0_eq (i : Fin 3) : b0 i = 1 := by simp only [b0, hB]; norm_num

lemma cost_empty : costSet I0 ∅ = 0 := by simp [costSet]
lemma cost_0 : costSet I0 {0} = 2 := by
  unfold costSet; rw [Finset.sum_singleton, c0]

/-- After buying `p₀` with `ρ = 1/2`, voter 2 (the only supporter of `p₁`) has budget `0`,
so `p₁` is not `(α, ρ)`-affordable for any `α > 0`, and the run stops at `{p₀}`. -/
lemma rest_stops (bf : Fin 3 → ℝ) (T : Finset (Fin 2))
    (h : BOSRun I0 I0.budget (bosUpdate I0 b0 0 (1 / 2)) {0} bf T) : T = {0} := by
  cases h with
  | stop _ _ _ => rfl
  | step _ _ _ _ p α ρ haff hbos _ _ =>
    exfalso
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    rcases hp with rfl | rfl
    · exact haff.1 (by simp)
    · obtain ⟨hα0, _, hρ, heq⟩ := hbos
      have hb2 : bosUpdate I0 b0 0 (1 / 2) 2 = 0 := by
        unfold bosUpdate; rw [supp0, if_pos (by simp), b0_eq, c0]; norm_num
      rw [supp1, Finset.sum_singleton, hb2, c1] at heq
      have : min (0 : ℝ) (α * ρ * 1) = 0 := min_eq_left (by positivity)
      rw [this] at heq
      linarith

lemma run_unique (bf : Fin 3 → ℝ) (T : Finset (Fin 2))
    (h : BOSRun I0 I0.budget b0 ∅ bf T) : T = {0} := by
  generalize hS : (∅ : Finset (Fin 2)) = S at h
  generalize hb : b0 = b at h
  have aff1 : AffordableAt I0 I0.budget ∅ 1 :=
    ⟨by simp, by rw [cost_empty, c1, hB]; norm_num⟩
  have aff0 : AffordableAt I0 I0.budget ∅ 0 :=
    ⟨by simp, by rw [cost_empty, c0, hB]; norm_num⟩
  have hpair : BOSAffordable I0 b0 0 1 (1 / 2) := by
    refine ⟨by norm_num, le_rfl, by norm_num, ?_⟩
    rw [supp0, Finset.sum_pair (by decide), c0, b0_eq, b0_eq]; norm_num
  cases h with
  | stop _ _ hstop =>
    exfalso; subst hS; subst hb
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); rw [cost_empty, c1, hB] at this; norm_num at this
    · have := hnone 1 aff1 2 (by rw [supp1]; simp)
      rw [b0_eq] at this; norm_num at this
  | step _ _ _ _ p α ρ haff hbos hmin hrest =>
    subst hS; subst hb
    have hmin0 := hmin 0 1 (1 / 2) aff0 hpair
    have hp : p = 0 ∨ p = 1 := by fin_cases p <;> simp
    obtain ⟨hα0, hα1, hρ, heq⟩ := hbos
    rcases hp with rfl | rfl
    · -- the charge parameter is forced to be ρ = 1/2
      rw [supp0, Finset.sum_pair (by decide), c0, b0_eq, b0_eq] at heq
      have hρ' : ρ = 1 / 2 := by
        rcases le_total 1 (α * ρ * 2) with hm | hm
        · rw [min_eq_left hm] at heq
          have hα : α = 1 := by linarith
          subst hα
          have : ρ / 1 ≤ 1 / 2 / 1 := hmin0
          rw [div_one, div_one] at this
          linarith
        · rw [min_eq_right hm] at heq
          have h4 : α * (4 * ρ - 2) = 0 := by linarith
          rcases mul_eq_zero.mp h4 with h | h
          · linarith
          · linarith
      subst hρ'
      have : insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} := by decide
      rw [this] at hrest
      exact rest_stops _ _ hrest
    · exfalso
      rw [supp1, Finset.sum_singleton, c1, b0_eq] at heq
      have h1 : α * 1 ≤ α * ρ * 1 := by
        have := min_le_right (1 : ℝ) (α * ρ * 1); linarith
      have hρ1 : 1 ≤ ρ := by nlinarith
      have hge : 1 ≤ ρ / α := by rw [le_div_iff₀ hα0]; nlinarith
      norm_num at hmin0
      linarith

end BOSNonExhAux

open BOSNonExhAux in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q) ∧
      ∀ Q, IsBOSOutcome I I.budget (fun _ => I.budget / n) ∅ Q →
        ¬ ExhaustiveAt I I.budget Q := by
  refine ⟨3, 2, I0, ?_, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_bos_outcome I0 I0.budget b0
      (fun i => by rw [b0_eq]; norm_num) ∅
    exact ⟨Q, hQ⟩
  · rintro Q ⟨bf, h⟩ hex
    have hQ := run_unique bf Q h
    subst hQ
    have := hex 1 (by decide)
    rw [cost_0, c1, hB] at this
    norm_num at this
