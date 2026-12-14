-- Prove2me | solution 1 for NAGFlow.GradCorr.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:56.593832+00:00
-- url     : https://prove2.me/submissions/ac7f68f4-81a5-41c9-8204-a3a1abbc825c

import Mathlib
import Definitions.hex_fd.hex_0b.Def_NAGFlow_GradCorr_Setting

open NAGFlow.PredCorr

private lemma kinetic_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a γ γ' μ : ℝ) (ha : 0 < a) (hγ : 0 < γ) (hμ : 0 ≤ μ)
    (hupdate : (γ' - γ) / a = μ - γ') (g x s v v' : V)
    (hv : (1 / a) • (v' - v) = (μ / γ) • (x - v') - (1 / γ) • g) :
    γ' / 2 * ‖v' - s‖ ^ 2 - γ / 2 * ‖v - s‖ ^ 2 ≤
      -a * (γ' / 2 * ‖v' - s‖ ^ 2) - γ / 2 * ‖v' - v‖ ^ 2 +
        a * (μ / 2 * ‖s - x‖ ^ 2 - inner ℝ g (v' - s)) := by
  have hvel := congrArg (fun w : V => inner ℝ w (v' - s)) hv
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left] at hvel
  field_simp at hvel
  have hcoef := congrArg (fun r : ℝ => r * ‖v' - s‖ ^ 2) ((div_eq_iff ha.ne').mp hupdate)
  have hprev := norm_sub_sq_real (v' - v) (v' - s)
  rw [sub_sub_sub_cancel_left, norm_sub_rev s v] at hprev
  have hdist := norm_add_sq_real (x - v') (v' - s)
  rw [sub_add_sub_cancel, norm_sub_rev x s] at hdist
  rw [hprev, hdist]
  linarith only [hvel, hcoef, mul_nonneg (mul_nonneg ha.le hμ) (sq_nonneg ‖x - v'‖)]

private lemma cross_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a γ : ℝ) (hγ : 0 < γ) (g d : V) :
    -γ / 2 * ‖d‖ ^ 2 - a * inner ℝ g d ≤ a ^ 2 / (2 * γ) * ‖g‖ ^ 2 := by
  have h := sq_nonneg ‖a • g + γ • d‖
  simp only [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  field_simp
  linarith only [h]

theorem solution {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : V → ℝ) (gradf : V → V) (μ : ℝ) (hf : NAGFlow.PredCorr.IsS1 f gradf μ)
    (xstar : V) (hxstar : ∀ y, f xstar ≤ f y)
    (αk γk γk1 : ℝ) (hα : 0 < αk) (hγ : 0 < γk)
    (hγk1 : (γk1 - γk) / αk = μ - γk1)
    (xk vk xk1 vk1 : V) (hstep : NAGFlow.PredCorr.IsGSStep gradf μ αk γk xk vk xk1 vk1) :
    NAGFlow.PredCorr.lyapPt f xstar xk1 vk1 γk1 - NAGFlow.PredCorr.lyapPt f xstar xk vk γk ≤
        -αk * NAGFlow.PredCorr.lyapPt f xstar xk1 vk1 γk1 - γk / 2 * ‖vk1 - vk‖ ^ 2
          - αk * inner ℝ (gradf xk1) (vk1 - vk) ∧
      NAGFlow.PredCorr.lyapPt f xstar xk1 vk1 γk1 - NAGFlow.PredCorr.lyapPt f xstar xk vk γk ≤
        -αk * NAGFlow.PredCorr.lyapPt f xstar xk1 vk1 γk1 + αk ^ 2 / (2 * γk) * ‖gradf xk1‖ ^ 2 := by
  have h81 : lyapPt f xstar xk1 vk1 γk1 - lyapPt f xstar xk vk γk ≤
      -αk * lyapPt f xstar xk1 vk1 γk1 - γk / 2 * ‖vk1 - vk‖ ^ 2
        - αk * inner ℝ (gradf xk1) (vk1 - vk) := by
    have hx := congrArg (fun w : V => inner ℝ (gradf xk1) w) hstep.x_eq
    rw [real_inner_smul_right] at hx
    field_simp at hx
    have hμ : 0 ≤ μ / 2 := div_nonneg hf.mu_nonneg (by norm_num)
    have hk := (mul_nonneg hμ (sq_nonneg ‖xk - xk1‖)).trans
      (hf.mu_convex xk xk1)
    have hs := mul_le_mul_of_nonneg_left (hf.mu_convex xstar xk1) hα.le
    have hv := kinetic_bound αk γk γk1 μ hα hγ hf.mu_nonneg hγk1
      (gradf xk1) xk1 xstar vk vk1 hstep.v_eq
    unfold lyapPt
    simp only [inner_sub_right] at hx hk hs hv ⊢
    linarith only [hx, hk, hs, hv]
  refine ⟨h81, h81.trans ?_⟩
  linarith only [cross_bound αk γk hγ (gradf xk1) (vk1 - vk)]
