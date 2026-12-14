-- Prove2me | solution 1 for NAGFlow.Flow.gamma_54
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:49.788801+00:00
-- url     : https://prove2.me/submissions/62a7a126-ba7f-45f1-93a1-844a6c2b1510

import Mathlib
import Definitions.hex_44.hex_c2.Def_NAGFlow_Flow_Setting

open NAGFlow.Flow Set Filter Topology

theorem solution (μ γ₀ : ℝ) (hμ : 0 ≤ μ) (hγ₀ : 0 < γ₀) :
    gammaFn μ γ₀ 0 = γ₀ ∧
    (∀ t : ℝ, HasDerivAt (gammaFn μ γ₀) (μ - gammaFn μ γ₀ t) t) ∧
    (∀ γ : ℝ → ℝ, γ 0 = γ₀ →
      (∀ t, 0 ≤ t → HasDerivWithinAt γ (μ - γ t) (Ici 0) t) →
      EqOn γ (gammaFn μ γ₀) (Ici 0)) ∧
    (∀ t : ℝ, 0 ≤ t → 0 < gammaFn μ γ₀ t) ∧
    (MonotoneOn (gammaFn μ γ₀) (Ici 0) ∨ AntitoneOn (gammaFn μ γ₀) (Ici 0)) ∧
    Tendsto (gammaFn μ γ₀) atTop (𝓝 μ) ∧
    (∀ t : ℝ, |gammaFn μ γ₀ t - μ| = |γ₀ - μ| * Real.exp (-t)) := by
  have h0 : gammaFn μ γ₀ 0 = γ₀ := by simp [gammaFn]
  have hd (t : ℝ) : HasDerivAt (gammaFn μ γ₀) (μ - gammaFn μ γ₀ t) t := by
    refine (((hasDerivAt_id' t).neg.exp.const_mul (γ₀ - μ)).const_add μ).congr_deriv ?_
    simp [gammaFn]
  refine ⟨h0, hd, ?_, ?_, ?_, ?_, ?_⟩
  · intro γ hγ hder t ht
    let F := fun s => (γ s - gammaFn μ γ₀ s) * Real.exp s
    have hF (s : ℝ) (hs : s ∈ Ici (0 : ℝ)) : HasDerivWithinAt F 0 (Ici 0) s := by
      refine (((hder s hs).sub (hd s).hasDerivWithinAt).mul
        (Real.hasDerivAt_exp s).hasDerivWithinAt).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    have hb := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : ℝ)) (C := 0) hF (fun _ _ => norm_zero.le) (self_mem_Ici) ht
    have heq : F t = F 0 := by simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using hb
    simpa [F, hγ, h0, Real.exp_ne_zero, sub_eq_zero] using heq
  · intro t ht
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
    calc
      0 < μ * (1 - Real.exp (-t)) + γ₀ * Real.exp (-t) :=
        add_pos_of_nonneg_of_pos (mul_nonneg hμ (sub_nonneg.mpr he))
          (mul_pos hγ₀ (Real.exp_pos _))
      _ = gammaFn μ γ₀ t := by unfold gammaFn; ring
  · rcases le_total (γ₀ - μ) 0 with h | h
    · left
      intro x _ y _ hxy
      exact add_le_add_right (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) h) μ
    · right
      intro x _ y _ hxy
      exact add_le_add_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hxy)) h) μ
  · unfold gammaFn
    simpa only [mul_zero, add_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (γ₀ - μ)).const_add μ
  · intro t
    rw [gammaFn, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
