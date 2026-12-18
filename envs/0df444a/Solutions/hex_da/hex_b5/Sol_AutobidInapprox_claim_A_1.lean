-- Prove2me | solution 1 for AutobidInapprox.claim_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:47:45.393486+00:00
-- url     : https://prove2.me/submissions/ad3dc2cb-fc23-4275-8c65-1b7d693800c8

import Mathlib
import Definitions.hex_c3.hex_f0.Def_AutobidInapprox_UpdateRules

noncomputable section
open Classical ENNReal

open AutobidInapprox in
theorem solution (ms M : ℝ) (h1 : 1 ≤ ms) (h2 : ms ≤ M) :
    (∃ c : ℝ, 0 < c ∧ IsSafeUpdate M ms c (psiStep ms M)) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧ IsSafeUpdate M ms c (psiPoly ms M d)) ∧
    (∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ IsSafeUpdate M ms c (psiExp ms M η)) := by
  have hof : ∀ s : ℝ, 0 < s → ¬ (ENNReal.ofReal (1 + s) < 1) := by
    intro s hs h
    rw [ENNReal.ofReal_lt_one] at h; linarith
  have hofT : ∀ s : ℝ, ENNReal.ofReal (1 + s) ≠ ⊤ := fun s => ENNReal.ofReal_ne_top
  have hofR : ∀ s : ℝ, 0 < s → (ENNReal.ofReal (1 + s)).toReal = 1 + s := by
    intro s hs; rw [ENNReal.toReal_ofReal (by linarith)]
  -- for finite r ≥ 1, r.toReal ≥ 1
  have hge : ∀ r : ℝ≥0∞, ¬ r < 1 → r ≠ ⊤ → 1 ≤ r.toReal := by
    intro r hr ht
    push Not at hr
    have := ENNReal.toReal_mono ht hr
    simpa using this
  have hmono : ∀ r r' : ℝ≥0∞, r ≤ r' → r' ≠ ⊤ → r.toReal ≤ r'.toReal := by
    intro r r' h ht; exact ENNReal.toReal_mono ht h
  refine ⟨⟨1, one_pos, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro r r' h
    unfold psiStep
    by_cases hr' : r' < 1
    · have : r < 1 := lt_of_le_of_lt h hr'
      simp [hr', this]
    · by_cases hr : r < 1
      · simp [hr, hr', h2]
      · simp [hr, hr']
  · intro r; unfold psiStep; split_ifs <;> constructor <;> linarith
  · intro r hr; unfold psiStep; simp [hr]
  · intro s hs; unfold psiStep; rw [if_neg (hof s hs)]; exact min_le_left _ _
  · intro d hd
    refine ⟨1, one_pos, ?_, ?_, ?_, ?_⟩
    · intro r r' h
      unfold psiPoly
      by_cases hr' : r' < 1
      · have : r < 1 := lt_of_le_of_lt h hr'
        simp [hr', this]
      · by_cases hr : r < 1
        · rw [if_pos hr, if_neg hr']
          split_ifs
          · exact h2
          · have := hge r' hr' (by assumption)
            refine le_min h2 ?_
            have : 1 ≤ r'.toReal ^ d := one_le_pow₀ this
            nlinarith
        · rw [if_neg hr, if_neg hr']
          by_cases ht' : r' = ⊤
          · rw [if_pos ht']; split_ifs
            · exact le_rfl
            · exact min_le_left _ _
          · have ht : r ≠ ⊤ := ne_top_of_le_ne_top ht' h
            rw [if_neg ht, if_neg ht']
            apply min_le_min_left
            have h0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
            have := pow_le_pow_left₀ h0 (hmono r r' h ht') d
            nlinarith
    · intro r; unfold psiPoly
      split_ifs with hr ht
      · constructor <;> linarith
      · constructor <;> linarith
      · have := hge r hr ht
        have h3 : 1 ≤ r.toReal ^ d := one_le_pow₀ this
        constructor
        · refine le_min (by linarith) ?_; nlinarith
        · exact min_le_left _ _
    · intro r hr; unfold psiPoly; simp [hr]
    · intro s hs; unfold psiPoly
      rw [if_neg (hof s hs), if_neg (hofT s), hofR s hs]
      apply min_le_min_left
      have hb : 1 + s ≤ (1 + s) ^ d := by
        calc 1 + s = (1 + s) ^ 1 := (pow_one _).symm
          _ ≤ (1 + s) ^ d := pow_le_pow_right₀ (by linarith) hd
      nlinarith
  · intro η hη
    refine ⟨η, hη, ?_, ?_, ?_, ?_⟩
    · intro r r' h
      unfold psiExp
      by_cases hr' : r' < 1
      · have : r < 1 := lt_of_le_of_lt h hr'
        simp [hr', this]
      · by_cases hr : r < 1
        · rw [if_pos hr, if_neg hr']
          split_ifs
          · exact h2
          · have := hge r' hr' (by assumption)
            refine le_min h2 ?_
            have : 1 ≤ Real.exp (η * (r'.toReal - 1)) :=
              Real.one_le_exp (by nlinarith)
            nlinarith
        · rw [if_neg hr, if_neg hr']
          by_cases ht' : r' = ⊤
          · rw [if_pos ht']; split_ifs
            · exact le_rfl
            · exact min_le_left _ _
          · have ht : r ≠ ⊤ := ne_top_of_le_ne_top ht' h
            rw [if_neg ht, if_neg ht']
            apply min_le_min_left
            have := hmono r r' h ht'
            have : Real.exp (η * (r.toReal - 1)) ≤ Real.exp (η * (r'.toReal - 1)) :=
              Real.exp_le_exp.2 (by nlinarith)
            nlinarith
    · intro r; unfold psiExp
      split_ifs with hr ht
      · constructor <;> linarith
      · constructor <;> linarith
      · have := hge r hr ht
        have h3 : 1 ≤ Real.exp (η * (r.toReal - 1)) := Real.one_le_exp (by nlinarith)
        constructor
        · refine le_min (by linarith) ?_; nlinarith
        · exact min_le_left _ _
    · intro r hr; unfold psiExp; simp [hr]
    · intro s hs; unfold psiExp
      rw [if_neg (hof s hs), if_neg (hofT s), hofR s hs]
      apply min_le_min_left
      have : 1 + η * s ≤ Real.exp (η * (1 + s - 1)) := by
        have := Real.add_one_le_exp (η * (1 + s - 1))
        have e : η * (1 + s - 1) = η * s := by ring
        rw [e] at this ⊢; linarith
      nlinarith
