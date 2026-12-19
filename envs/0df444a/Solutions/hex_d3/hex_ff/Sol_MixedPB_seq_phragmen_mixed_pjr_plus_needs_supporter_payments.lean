-- Prove2me | solution 1 for MixedPB.seq_phragmen_mixed_pjr_plus_needs_supporter_payments
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:09:01.619027+00:00
-- url     : https://prove2.me/submissions/f2310fcf-6a1e-4b98-b293-6214102537ec

import Theorems.hex_5a.hex_fe.Thm_MixedPB_exists_seq_phragmen_outcome
set_option autoImplicit false
open MixedPB

namespace PhragMixNeedAux

noncomputable def I0 : Instance 2 (Fin 3) where
  budget := 4
  approvals := ![{0, 1}, {2}]
  cost := ![10, 4, 1]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp1 : supporters I0 1 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp2 : supporters I0 2 = {1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma c0 : I0.cost 0 = 10 := rfl
lemma c1 : I0.cost 1 = 4 := rfl
lemma c2 : I0.cost 2 = 1 := rfl
lemma hB : I0.budget = 4 := rfl

/-- Voter 1 pays for project 0, which only voter 0 approves. -/
noncomputable def y0 : Fin 3 → Fin 2 → ℝ := fun q i => if q = 0 ∧ i = 1 then 10 else 0

noncomputable def π0 : Fin 2 → ℝ := fun i => ∑ q ∈ ({0} : Finset (Fin 3)), y0 q i
lemma pi_0 : π0 0 = 0 := by simp [π0, y0]
lemma pi_1 : π0 1 = 10 := by simp [π0, y0]

lemma cost_0 : costSet I0 {0} = 10 := by unfold costSet; rw [Finset.sum_singleton, c0]
lemma cost_01 : costSet I0 (insert 1 {0}) = 14 := by
  unfold costSet; rw [Finset.sum_insert (by decide), Finset.sum_singleton, c0, c1]; norm_num

lemma Bt : costSet I0 {0} + 1 * I0.budget = 14 := by rw [cost_0, hB]; norm_num

lemma rest (ℓ ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 14 ℓ (insert 1 {0}) ℓf T) : T = insert 1 {0} := by
  cases h with
  | stop _ _ _ => rfl
  | step _ _ _ _ p t haff _ _ _ =>
    exfalso
    obtain ⟨hpS, hfit⟩ := haff
    rw [cost_01] at hfit
    fin_cases p
    · exact hpS (by decide)
    · exact hpS (by decide)
    · simp only [Fin.reduceFinMk] at hfit; rw [c2] at hfit
      norm_num at hfit

lemma run_unique (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 14 π0 {0} ℓf T) : T = insert 1 {0} := by
  have aff1 : AffordableAt I0 14 {0} 1 := ⟨by decide, by rw [cost_0, c1]; norm_num⟩
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex 1 (by decide); rw [cost_0, c1] at this; norm_num at this
    · have := hnone 1 aff1; rw [supp1] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    fin_cases p
    · exact absurd (Finset.mem_singleton_self _) haff.1
    · exact rest _ _ _ hrest
    · exfalso
      have ht' : phragmenEarned I0 π0 2 t = I0.cost 2 := ht
      unfold phragmenEarned at ht'
      rw [supp2, Finset.sum_singleton, pi_1, c2] at ht'
      have htv : t = 11 := by
        rcases le_total 0 (t - 10) with h0 | h0
        · rw [max_eq_right h0] at ht'; linarith
        · rw [max_eq_left h0] at ht'; norm_num at ht'
      have hm := hmin 1 aff1 4 (by rw [htv]; norm_num)
      unfold phragmenEarned at hm
      rw [supp1, Finset.sum_singleton, pi_0, c1] at hm
      norm_num at hm

end PhragMixNeedAux

open PhragMixNeedAux in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (α : ℝ) (P₀ : Finset (Fin m)) (y : Fin m → Fin n → ℝ),
      0 < α ∧ α ≤ 1 ∧ (∀ q i, 0 ≤ y q i) ∧ (∀ q ∈ P₀, ∑ i, y q i = I.cost q) ∧
      (∃ Q, IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget) (fun i => ∑ q ∈ P₀, y q i) P₀ Q) ∧
      ∀ Q, IsSeqPhragmenOutcome I (costSet I P₀ + α * I.budget) (fun i => ∑ q ∈ P₀, y q i) P₀ Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ α * (N'.card : ℝ) * I.budget / (n : ℝ) := by
  refine ⟨2, 3, I0, 1, {0}, y0, by norm_num, le_rfl, ?_, ?_, ?_, ?_⟩
  · intro q i; unfold y0; split_ifs <;> norm_num
  · intro q hq
    rw [Finset.mem_singleton] at hq; subst hq
    rw [Fin.sum_univ_two, c0]; simp [y0]
  · obtain ⟨Q, hQ, -⟩ := exists_seq_phragmen_outcome I0 (costSet I0 {0} + 1 * I0.budget) π0 {0}
    exact ⟨Q, hQ⟩
  · rintro Q ⟨ℓf, h⟩
    rw [Bt] at h
    have hQ := run_unique ℓf Q h
    subst hQ
    refine ⟨{1}, Finset.singleton_nonempty _, 2, ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨?_, by decide⟩
      unfold commonApproved; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [I0]
    · have hf : ((insert 1 {0} : Finset (Fin 3)).filter fun q => ∃ i ∈ ({1} : Finset (Fin 2)), q ∈ I0.approvals i) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨hq, i, rfl, hqi⟩
        rcases hq with rfl | rfl <;> simp [I0] at hqi
      rw [hf, c2, hB]; simp [costSet]; norm_num
