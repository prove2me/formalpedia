-- Prove2me | solution 1 for CertRandQROM.lemma_7_7_events
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:07:56.363301+00:00
-- url     : https://prove2.me/submissions/a51167f8-73bc-482c-9148-9c3c4fde8694

import Mathlib
import Definitions.hex_52.hex_e0.Def_CertRandQROM_Event1
import Definitions.hex_cc.hex_84.Def_CertRandQROM_Event2
import Definitions.hex_8a.hex_cf.Def_CertRandQROM_Event3

open CertRandQROM

theorem solution {n : ℕ} {S W : Type} [Fintype S] [DecidableEq S] [Fintype W]
    [DecidableEq W] {Q : ℕ} (C : Finset (Fin n → S))
    (A : QueryAlg (Fin n × S) W (Option (Fin n → S)) Q) (h : Fin n × S → Bool) (δ : ℝ)
    (hδ : 0 < δ) (hInf s : ℕ) (h₁ : Event1 C A δ hInf h)
    (h₂ : Event2 C A (δ * ((2 : ℝ) ^ hInf)⁻¹) s h) :
    ∃ x : Fin n → S, Event3 C A (δ * ((2 : ℝ) ^ hInf)⁻¹) s h x := by
  obtain ⟨hacc, hent⟩ := h₁
  have hpos : 0 < accProb C A h := lt_of_lt_of_le hδ hacc
  -- a maximiser `o` of the conditional law
  obtain ⟨o, -, ho⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty (α := Option (Fin n → S))) (condOut C A h)
  -- some correct string has positive output probability
  have hexists : ∃ x : Fin n → S, IsCorrect C h x ∧ 0 < outProb A h (some x) := by
    by_contra hcon
    push_neg at hcon
    have : accProb C A h ≤ 0 := by
      unfold accProb
      apply Finset.sum_nonpos
      intro x _
      split_ifs with hx
      · exact hcon x hx
      · exact le_rfl
    linarith
  obtain ⟨x0, hx0c, hx0p⟩ := hexists
  have hPx0 : 0 < condOut C A h (some x0) := by
    simp only [condOut, if_pos hx0c]
    exact div_pos hx0p hpos
  have hMpos : 0 < condOut C A h o := by
    rw [← ho]
    exact lt_of_lt_of_le hPx0 (Finset.le_sup' (condOut C A h) (Finset.mem_univ _))
  -- the min-entropy bound gives `condOut o ≥ 2^{-h∞}`
  have hMge : ((2 : ℝ) ^ hInf)⁻¹ ≤ condOut C A h o := by
    have h2 : -Real.logb 2 (condOut C A h o) ≤ (hInf : ℝ) := by
      have := hent
      unfold CommitOpen.Benign.minEntropy at this
      rw [ho] at this
      exact this
    have h3 : -(hInf : ℝ) ≤ Real.logb 2 (condOut C A h o) := by linarith
    have h4 : (2 : ℝ) ^ (-(hInf : ℝ)) ≤ condOut C A h o := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hMpos] at h3
      exact h3
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast] at h4
    exact h4
  -- identify the maximiser
  cases o with
  | none => simp [condOut] at hMpos
  | some x =>
    by_cases hx : IsCorrect C h x
    · refine ⟨x, h₂ x hx, ?_, hx⟩
      have hPx : condOut C A h (some x) = outProb A h (some x) / accProb C A h := by
        simp only [condOut, if_pos hx]
      rw [hPx, le_div_iff₀ hpos] at hMge
      calc δ * ((2 : ℝ) ^ hInf)⁻¹ ≤ accProb C A h * ((2 : ℝ) ^ hInf)⁻¹ := by
            apply mul_le_mul_of_nonneg_right hacc (by positivity)
        _ = ((2 : ℝ) ^ hInf)⁻¹ * accProb C A h := by ring
        _ ≤ outProb A h (some x) := hMge
    · simp [condOut, hx] at hMpos
