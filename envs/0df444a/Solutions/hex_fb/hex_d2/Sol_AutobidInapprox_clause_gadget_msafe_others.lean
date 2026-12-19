-- Prove2me | solution 1 for AutobidInapprox.clause_gadget_msafe_others
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:29:18.063993+00:00
-- url     : https://prove2.me/submissions/bafb833f-d0db-4071-8aca-818b63a8d06c

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical
open AutobidInapprox

namespace CGO

variable (k : ℕ) (ε M : ℝ)

lemma one_ne : (1 : Fin (k + 2)) ≠ 0 := by simp [Fin.ext_iff]

lemma vC0 : (clauseGadget k ε M).val 0 0 = 1 + ε := by simp [clauseGadget]
lemma vC1 : (clauseGadget k ε M).val 0 1 = (1 + ε) / M := by simp [clauseGadget]
lemma vI1 : (clauseGadget k ε M).val 1 1 = 1 := by simp [clauseGadget, one_ne k]
lemma vL0 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 0 = 1 / M := by simp [clauseGadget, h0, h1]
lemma vL1 (i : Fin (k + 2)) (h0 : i ≠ 0) (h1 : i ≠ 1) :
    (clauseGadget k ε M).val i 1 = 0 := by simp [clauseGadget, h0, h1]
lemma vI0 : (clauseGadget k ε M).val 1 0 = 0 := by simp [clauseGadget, one_ne k]
lemma IM : (clauseGadget k ε M).M = M := rfl

end CGO

theorem solution (k : ℕ) (ε μ M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M) :
    (clauseGadget k ε M).msafe μ 1 = 0 ∧
      ∀ l : Fin (k + 2), l ≠ 0 → l ≠ 1 → (clauseGadget k ε M).msafe μ l = (1 - μ) * M := by
  have hM0 : 0 < M := by linarith
  have h1e : 0 < 1 + ε := by linarith
  have hM1 : 1 < M := by linarith
  have e : M / (1 + ε) * ((1 + ε) / M) = 1 := by field_simp
  constructor
  · -- incumbent: nothing is pacing dominated
    have hset : {mi | 1 ≤ mi ∧ (clauseGadget k ε M).PacingDominated 1 mi} = ∅ := by
      ext mi
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro h1 ⟨m', hm', -, h⟩
      have hlo : 1 ≤ M / (1 + ε) := by rw [le_div_iff₀ h1e]; linarith
      have hhi : M / (1 + ε) ≤ M := div_le_self hM0.le (by linarith)
      have := h (fun _ => M / (1 + ε)) (fun _ _ => ⟨hlo, by rw [CGO.IM]; exact hhi⟩) 1
        (fun i' hi' => by
          rw [CGO.vI1]
          by_cases h0 : i' = 0
          · subst h0; rw [CGO.vC1, e]; linarith
          · rw [CGO.vL1 k ε M i' h0 hi']; linarith) 0 (CGO.one_ne k).symm
      rw [CGO.vC1, CGO.vI1, e] at this
      exact lt_irrefl _ this
    unfold Instance.msafe
    rw [hset, Real.sSup_empty, mul_zero]
  · intro l hl0 hl1
    have hset : {mi | 1 ≤ mi ∧ (clauseGadget k ε M).PacingDominated l mi} = Set.Ico 1 M := by
      ext mi
      simp only [Set.mem_ofPred_eq, Set.mem_Ico]
      constructor
      · rintro ⟨h1, m', hm', hm'M, -⟩; exact ⟨h1, lt_of_lt_of_le hm' (by rwa [CGO.IM] at hm'M)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨h1, M, h2, by rw [CGO.IM], fun mo hmo j hj i' hi' => ?_⟩
        exfalso
        have hC := hj 0 (Ne.symm hl0)
        have hmC := (hmo 0 (Ne.symm hl0)).1
        have hj01 : j = 0 ∨ j = 1 := by fin_cases j <;> simp
        rcases hj01 with rfl | rfl
        · rw [CGO.vC0, CGO.vL0 k ε M l hl0 hl1] at hC
          have : M * (1 / M) = 1 := by field_simp
          nlinarith
        · rw [CGO.vC1, CGO.vL1 k ε M l hl0 hl1] at hC
          have : 0 < mo 0 * ((1 + ε) / M) := by positivity
          linarith
    unfold Instance.msafe
    rw [hset, csSup_Ico hM1]
