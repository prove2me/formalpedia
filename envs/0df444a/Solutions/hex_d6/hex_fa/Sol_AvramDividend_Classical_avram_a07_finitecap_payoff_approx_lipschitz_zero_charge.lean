-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_finitecap_payoff_approx_lipschitz_zero_charge
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:49:28.944258+00:00
-- url     : https://prove2.me/submissions/9fae6592-402d-4a15-ba52-908c1be9c149

import Mathlib
open Set
noncomputable section

theorem solution (w : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hw : ContinuousOn w (Ici 0)) (hn : ∀ z < 0, w z = 0)
    (ε : ℝ) (he : 0 < ε) :
    let V : ℝ → ℝ := fun z => if z ≤ c then w z else w c + (z-c)
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ, a ≤ b →
      V b - V a ≤ ε + L * (b-a) + (if a < 0 ∧ 0 ≤ b then w 0 else 0) := by
  intro V
  have hcpt : IsCompact (Icc (0 : ℝ) c) := isCompact_Icc
  have hwc : ContinuousOn w (Icc 0 c) := hw.mono (fun x hx => hx.1)
  obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuousOn_iff.mp
    (hcpt.uniformContinuousOn_of_continuous hwc) ε he
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn hwc
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK 0 ⟨le_rfl, hc⟩)
  set cl : ℝ → ℝ := fun z => max 0 (min z c) with hcl
  have hcl_mem : ∀ z, cl z ∈ Icc (0 : ℝ) c := fun z =>
    ⟨le_max_left _ _, max_le hc (min_le_right _ _)⟩
  have hcl_lip : ∀ a b, a ≤ b → cl b - cl a ≤ b - a ∧ 0 ≤ cl b - cl a := by
    intro a b hab
    simp only [hcl]
    constructor
    · simp only [min_def, max_def]
      split_ifs <;> linarith
    · exact sub_nonneg.mpr (max_le_max le_rfl (min_le_min hab le_rfl))
  -- V on [0,∞) through the clamp
  have hV : ∀ z, 0 ≤ z → V z = w (cl z) + max (z - c) 0 := by
    intro z hz
    simp only [V, hcl]
    by_cases hzc : z ≤ c
    · rw [if_pos hzc, min_eq_left hzc, max_eq_right hz, max_eq_right (by linarith)]; ring
    · push_neg at hzc
      rw [if_neg (not_le.mpr hzc), min_eq_right hzc.le, max_eq_right hc, max_eq_left (by linarith)]
  set L := 1 + 2 * K / δ with hL
  have hL0 : 0 ≤ L := by positivity
  have hW : ∀ a b, a ≤ b → w (cl b) - w (cl a) ≤ ε + (2 * K / δ) * (b - a) := by
    intro a b hab
    obtain ⟨h1, h2⟩ := hcl_lip a b hab
    by_cases hd : b - a < δ
    · have := hδw (cl b) (hcl_mem b) (cl a) (hcl_mem a) (by
        rw [Real.dist_eq, abs_of_nonneg h2]; linarith)
      rw [Real.dist_eq] at this
      have hpos : 0 ≤ (2 * K / δ) * (b - a) := by
        apply mul_nonneg (by positivity); linarith
      linarith [le_abs_self (w (cl b) - w (cl a))]
    · push_neg at hd
      have hb := hK (cl b) (hcl_mem b)
      have ha := hK (cl a) (hcl_mem a)
      rw [Real.norm_eq_abs] at ha hb
      have : 2 * K ≤ (2 * K / δ) * (b - a) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
      linarith [abs_le.mp ha, abs_le.mp hb]
  have hA : ∀ a b, 0 ≤ a → a ≤ b → V b - V a ≤ ε + L * (b - a) := by
    intro a b ha hab
    rw [hV b (ha.trans hab), hV a ha]
    have h1 := hW a b hab
    have h2 : max (b - c) 0 - max (a - c) 0 ≤ b - a := by
      simp only [max_def]
      split_ifs <;> linarith
    have : L * (b - a) = (b - a) + (2 * K / δ) * (b - a) := by rw [hL]; ring
    linarith
  refine ⟨L, hL0, fun a b hab => ?_⟩
  have hVneg : ∀ z, z < 0 → V z = 0 := by
    intro z hz; simp only [V]; rw [if_pos (by linarith)]; exact hn z hz
  by_cases ha : 0 ≤ a
  · have hif : ¬ (a < 0 ∧ 0 ≤ b) := fun h => absurd h.1 (not_lt.mpr ha)
    rw [if_neg hif, add_zero]; exact hA a b ha hab
  · push_neg at ha
    by_cases hb : 0 ≤ b
    · rw [if_pos ⟨ha, hb⟩, hVneg a ha]
      have h0 := hA 0 b le_rfl hb
      have hV0 : V 0 = w 0 := by simp only [V]; rw [if_pos hc]
      rw [hV0] at h0
      have : L * (b - 0) ≤ L * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hL0
      linarith
    · push_neg at hb
      have hif : ¬ (a < 0 ∧ 0 ≤ b) := fun h => absurd h.2 (not_le.mpr hb)
      rw [if_neg hif, hVneg a ha, hVneg b hb]
      have : 0 ≤ L * (b - a) := mul_nonneg hL0 (by linarith)
      linarith
