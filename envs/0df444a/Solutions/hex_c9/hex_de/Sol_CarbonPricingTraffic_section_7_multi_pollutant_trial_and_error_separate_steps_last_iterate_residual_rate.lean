-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_last_iterate_residual_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:07:42.192626+00:00
-- url     : https://prove2.me/submissions/56e9e9cf-1533-49a2-86a5-b9b75a2f0249

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_3a.hex_73.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_residual_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, ((n : ℝ) + 1) * ∑ j, (lam (n + 1) j - lam n j) ^ 2 / w j ≤
      2 * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  have hmono := section_7_multi_pollutant_trial_and_error_separate_steps_residual_monotone N τ μ hμ hsm
    g B w hw xs hxs α hα (by linarith) lam h0 hstep
  set Cw := ∑ j, w j * ∑ ip, g j ip ^ 2 with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hw j).le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hfirm : ∀ u v : ℝ, (max 0 u - max 0 v) ^ 2 ≤ (max 0 u - max 0 v) * (u - v) := by
    intro u v
    rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
    · rw [max_eq_right hu, max_eq_right hv]; exact le_of_eq (by ring)
    · rw [max_eq_right hu, max_eq_left hv]; nlinarith
    · rw [max_eq_left hu, max_eq_right hv]; nlinarith
    · rw [max_eq_left hu, max_eq_left hv]; simp
  have hfix : ∀ j, max 0 (ls j + α * w j * (Gt j xstar - B j)) = ls j := by
    intro j
    rcases (hls j).eq_or_lt with h | h
    · rw [← h, zero_add]
      exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hα.le (hw j).le)
        (by simp only [hGt]; linarith [hB j]))
    · have hb : Gt j xstar = B j := by
        have := hcs j
        rcases mul_eq_zero.mp this with h' | h'
        · linarith
        · simp only [hGt]; linarith
      rw [hb, sub_self, mul_zero, add_zero]
      exact max_eq_right h.le
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 / w j with hD
  set R : ℕ → ℝ := fun k => ∑ j, (lam (k + 1) j - lam k j) ^ 2 / w j with hR
  have hone : ∀ k, R k ≤ 2 * (D k - D (k + 1)) := by
    intro k
    set l := lam k with hl
    set dG : J → ℝ := fun j => Gt j (xs l) - Gt j xstar with hdG
    set P := -∑ j, (l j - ls j) * dG j with hP
    set Q := ∑ j, w j * dG j ^ 2 with hQ
    set E := ∑ ip, (xs l ip - xstar ip) ^ 2 with hE
    have hxl := hxs l (hnn k)
    have hPE : μ * E ≤ P :=
      (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls l xstar (xs l) hxstar hxl).1
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hP0 : 0 ≤ P := le_trans (mul_nonneg hμ.le hE0) hPE
    have hQE : Q ≤ Cw * E := by
      have hj : ∀ j, dG j ^ 2 ≤ (∑ ip, g j ip ^ 2) * E := by
        intro j
        have hd : dG j = ∑ ip, g j ip * (xs l ip - xstar ip) := by
          simp only [hdG, hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
        rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      calc Q ≤ ∑ j, w j * ((∑ ip, g j ip ^ 2) * E) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj j) (hw j).le
        _ = Cw * E := by rw [hCw, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    have hcoc : μ * Q ≤ Cw * P := by
      have h1 : μ * Q ≤ μ * (Cw * E) := mul_le_mul_of_nonneg_left hQE hμ.le
      have h2 : Cw * (μ * E) ≤ Cw * P := mul_le_mul_of_nonneg_left hPE hCw0
      nlinarith
    -- per-coordinate estimate
    have hj : ∀ j, (lam (k + 1) j - l j) ^ 2 / w j / 2 ≤ (l j - ls j) ^ 2 / w j -
        (lam (k + 1) j - ls j) ^ 2 / w j + 2 * α * ((l j - ls j) * dG j) +
        2 * α ^ 2 * (w j * dG j ^ 2) := by
      intro j
      have hf := hfirm (l j + α * w j * (Gt j (xs l) - B j)) (ls j + α * w j * (Gt j xstar - B j))
      rw [hfix j, ← hstep k j] at hf
      have heq : l j + α * w j * (Gt j (xs l) - B j) - (ls j + α * w j * (Gt j xstar - B j)) =
          (l j - ls j) + α * (w j * dG j) := by
        simp only [hdG]; ring
      rw [heq] at hf
      have hj0 : (lam (k + 1) j - l j) ^ 2 ≤ 2 * ((l j - ls j) ^ 2 - (lam (k + 1) j - ls j) ^ 2) +
          4 * α * ((l j - ls j) * (w j * dG j)) + 4 * α ^ 2 * (w j * dG j) ^ 2 := by
        nlinarith [sq_nonneg (lam (k + 1) j - l j - 2 * α * (w j * dG j))]
      have hwj := hw j
      have hwne := (hw j).ne'
      rw [div_div, div_le_iff₀ (by positivity)]
      have hid : ((l j - ls j) ^ 2 / w j - (lam (k + 1) j - ls j) ^ 2 / w j +
          2 * α * ((l j - ls j) * dG j) + 2 * α ^ 2 * (w j * dG j ^ 2)) * (w j * 2) =
          2 * ((l j - ls j) ^ 2 - (lam (k + 1) j - ls j) ^ 2) +
          4 * α * ((l j - ls j) * (w j * dG j)) + 4 * α ^ 2 * (w j * dG j) ^ 2 := by
        field_simp
        ring
      rw [hid]
      exact hj0
    have hsum : R k / 2 ≤ D k - D (k + 1) - 2 * α * P + 2 * α ^ 2 * Q := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj j
      simp only [hR, hD, hP, hQ, Finset.sum_div, mul_neg, sub_neg_eq_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at this
      linarith
    have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (Cw * P) := by
      have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
      linarith
    have h2 : α ^ 2 * (Cw * P) ≤ α * (μ * P) := by
      have : α * Cw * P ≤ μ * P := mul_le_mul_of_nonneg_right hαC hP0
      nlinarith
    have h3 : μ * (α ^ 2 * Q) ≤ μ * (α * P) := by nlinarith
    have h4 : α ^ 2 * Q ≤ α * P := le_of_mul_le_mul_left h3 hμ
    linarith
  have htel : ∀ n, ∑ k ∈ Finset.range n, R k ≤ 2 * (D 0 - D n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have := hone m
      linarith
  have hD0 : ∀ n, 0 ≤ D n := fun n => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (hw j).le
  have hanti : Antitone R := antitone_nat_of_succ_le fun k => hmono k
  intro n
  have hle : ∀ k ∈ Finset.range (n + 1), R n ≤ R k := fun k hk =>
    hanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have := htel (n + 1)
  have := hD0 (n + 1)
  push_cast at hs
  change ((n : ℝ) + 1) * R n ≤ 2 * D 0
  linarith
