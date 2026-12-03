-- Prove2me | solution 1 for GoldenRatioVI.eq_26_cross_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:53:27.213025+00:00
-- url     : https://prove2.me/submissions/3f53257c-6d7f-450a-be14-4a63b9cedd44

import Mathlib
import Definitions.hex_53.hex_0f.Def_GoldenRatioVI_IsEGRAALRun

open GoldenRatioVI

theorem eq26_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Set E} {g : E → ℝ} {F : E → E} {phi lam0 lbar : ℝ}
    {z zbar : ℕ → E} {lam theta : ℕ → ℝ}
    (hphi : 1 < phi) (hlam0 : 0 < lam0) (hlbar : 0 < lbar)
    (hrun : IsEGRAALRun D g F phi lam0 lbar z zbar lam theta) :
    ∀ k, 0 < lam k ∧ 0 < theta k := by
  obtain ⟨-, hl0, ht0, hstep⟩ := hrun
  intro k
  induction k with
  | zero => exact ⟨hl0 ▸ hlam0, by rw [ht0]; norm_num⟩
  | succ j ih =>
    obtain ⟨hl, -, -, ht⟩ := hstep (j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hl ht
    have hphi0 : 0 < phi := by linarith
    have hrho : 0 < (1 / phi + 1 / phi ^ 2) * lam j := by
      have := ih.1; positivity
    have hlpos : 0 < lam (j + 1) := by
      rw [hl, egraalStep]
      split_ifs with hF
      · exact lt_min hrho hlbar
      · have hz : z (j + 1) - z j ≠ 0 := by
          intro h; exact hF (by rw [sub_eq_zero.mp h])
        have hF' : F (z (j + 1)) - F (z j) ≠ 0 := sub_ne_zero.mpr hF
        have h1 := ih.1; have h2 := ih.2
        have : 0 < ‖z (j + 1) - z j‖ := norm_pos_iff.mpr hz
        have : 0 < ‖F (z (j + 1)) - F (z j)‖ := norm_pos_iff.mpr hF'
        exact lt_min (lt_min hrho (by positivity)) hlbar
    refine ⟨hlpos, ?_⟩
    rw [ht]; have := ih.1; positivity

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} {g : E → ℝ} {F : E → E} {phi lam0 lbar : ℝ}
    {z zbar : ℕ → E} {lam theta : ℕ → ℝ}
    (hphi : 1 < phi) (hphiG : phi ≤ Real.goldenRatio) (hlam0 : 0 < lam0) (hlbar : 0 < lbar)
    (hrun : IsEGRAALRun D g F phi lam0 lbar z zbar lam theta) (k : ℕ) (hk : 1 ≤ k) :
    2 * lam k * inner ℝ (F (z k) - F (z (k - 1))) (z k - z (k + 1)) ≤
      theta k / 2 * ‖z (k + 1) - z k‖ ^ 2 + theta (k - 1) / 2 * ‖z k - z (k - 1)‖ ^ 2 := by
  have hpos := eq26_pos hphi hlam0 hlbar hrun
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hl, -, -, ht⟩ := hrun.2.2.2 (j + 1) (by omega)
  simp only [Nat.add_sub_cancel] at hl ht ⊢
  have hphi0 : 0 < phi := by linarith
  obtain ⟨hlj, htj⟩ := hpos j
  obtain ⟨hlk, htk⟩ := hpos (j + 1)
  set a := ‖F (z (j + 1)) - F (z j)‖ with ha
  set b := ‖z (j + 1) - z (j + 2)‖ with hb
  set c := ‖z (j + 1) - z j‖ with hc
  have hb' : ‖z (j + 2) - z (j + 1)‖ = b := by rw [hb, norm_sub_rev]
  rw [hb']
  have h18 : (lam (j + 1) * a) ^ 2 ≤ theta (j + 1) * theta j / 4 * c ^ 2 := by
    by_cases hF : F (z (j + 1)) = F (z j)
    · have : a = 0 := by rw [ha, hF, sub_self, norm_zero]
      rw [this]; have : 0 ≤ theta (j + 1) * theta j / 4 * c ^ 2 := by positivity
      simpa using this
    · have hapos : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr hF)
      have hle : lam (j + 1) ≤ phi * theta j / (4 * lam j) * (c ^ 2 / a ^ 2) := by
        rw [hl, egraalStep, if_neg hF]
        exact (min_le_left _ _).trans (min_le_right _ _)
      have key : lam (j + 1) * a ^ 2 ≤ phi * theta j / (4 * lam j) * c ^ 2 := by
        have := mul_le_mul_of_nonneg_right hle (sq_nonneg a)
        calc lam (j + 1) * a ^ 2 ≤ phi * theta j / (4 * lam j) * (c ^ 2 / a ^ 2) * a ^ 2 := this
          _ = phi * theta j / (4 * lam j) * c ^ 2 := by field_simp
      rw [ht]
      calc (lam (j + 1) * a) ^ 2 = lam (j + 1) * (lam (j + 1) * a ^ 2) := by ring
        _ ≤ lam (j + 1) * (phi * theta j / (4 * lam j) * c ^ 2) :=
          mul_le_mul_of_nonneg_left key hlk.le
        _ = lam (j + 1) / lam j * phi * theta j / 4 * c ^ 2 := by field_simp
  have hcs : 2 * lam (j + 1) * inner ℝ (F (z (j + 1)) - F (z j)) (z (j + 1) - z (j + 2)) ≤
      2 * (lam (j + 1) * a) * b := by
    have := real_inner_le_norm (F (z (j + 1)) - F (z j)) (z (j + 1) - z (j + 2))
    nlinarith
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hc0 : 0 ≤ c := norm_nonneg _
  have hR : 0 ≤ theta (j + 1) / 2 * b ^ 2 + theta j / 2 * c ^ 2 := by positivity
  have hsq : (2 * (lam (j + 1) * a) * b) ^ 2 ≤
      (theta (j + 1) / 2 * b ^ 2 + theta j / 2 * c ^ 2) ^ 2 := by
    have e1 : (2 * (lam (j + 1) * a) * b) ^ 2 ≤ theta (j + 1) * theta j * c ^ 2 * b ^ 2 := by
      have := mul_le_mul_of_nonneg_right h18 (sq_nonneg (2 * b))
      nlinarith
    nlinarith [sq_nonneg (theta (j + 1) / 2 * b ^ 2 - theta j / 2 * c ^ 2)]
  have hL : 0 ≤ 2 * (lam (j + 1) * a) * b := by positivity
  have := (pow_le_pow_iff_left₀ hL hR (by norm_num : (2 : ℕ) ≠ 0)).mp hsq
  linarith
