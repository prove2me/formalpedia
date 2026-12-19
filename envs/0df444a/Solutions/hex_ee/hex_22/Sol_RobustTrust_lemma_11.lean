-- Prove2me | solution 1 for RobustTrust.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:42:56.253344+00:00
-- url     : https://prove2.me/submissions/2ac87d03-3d4c-4537-ab77-f3ce8ac8d403

import Mathlib
import Definitions.hex_c0.hex_49.Def_RobustTrust_Extensions
open MeasureTheory ProbabilityTheory Set

open RobustTrust

private theorem evenDeriv (f : ℝ → ℝ) (h : ∀ r, f (-r) = f r) : deriv f 0 = 0 := by
  have hh := deriv_comp_neg f 0
  simp only [h, neg_zero] at hh
  linarith

private theorem radialZero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → ℝ) (y : E) : fderiv ℝ (fun x : E => f ‖x‖) 0 y = 0 := by
  by_cases h : DifferentiableAt ℝ (fun x : E => f ‖x‖) 0
  · have hl : HasDerivAt (fun t : ℝ => t • y) y 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).smul_const y
    have e := (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv
    exact e.symm.trans (evenDeriv _ (fun t => by simp))
  · simp [fderiv_zero_of_not_differentiableAt h]

private theorem radialFormula {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : ℝ → ℝ) (hd : Differentiable ℝ f) (h0 : deriv f 0 = 0)
    (n : E) (hn : ‖n‖ = 1) (μ : E) (r : ℝ) (hr : 0 ≤ r) :
    radialBregman f μ (r • n) = f ‖μ‖ - f r - deriv f r * (inner ℝ n μ - r) := by
  have normeq : ‖r • n‖ = r := by rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hr]
  unfold radialBregman
  rw [normeq, inner_gradient_left]
  rcases hr.eq_or_lt with h|h
  · subst r; simp [radialZero, h0]
  have hs := (hasStrictFDerivAt_norm_sq (r • n)).hasFDerivAt.sqrt
    (show ‖r • n‖ ^ 2 ≠ 0 by rw [normeq]; positivity)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hs
  have hcomp := ((hd r).hasDerivAt.comp_hasFDerivAt_of_eq (r • n) hs normeq.symm).fderiv
  change f ‖μ‖ - f r - fderiv ℝ (f ∘ (fun x : E => ‖x‖)) (r • n) (μ - r • n) = _
  rw [hcomp]
  simp [normeq, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn]
  <;> field_simp <;> ring_nf <;> simp

theorem solution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] (Ut : ℝ → ℝ) (hC2 : ContDiff ℝ 2 Ut) (heven : ∀ r, Ut (-r) = Ut r)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hpos : ∀ r ∈ Icc (0 : ℝ) r₀, 0 < deriv (deriv Ut) r)
    (n : E) (hn : ‖n‖ = 1) :
    (∀ r ∈ Ioc (0 : ℝ) r₀, ∀ μ μ' : E, ‖μ‖ ≤ r₀ → ‖μ'‖ = ‖μ‖ →
        -inner ℝ n μ < -inner ℝ n μ' → radialBregman Ut μ (r • n) < radialBregman Ut μ' (r • n)) ∧
      ∀ μ : E, ‖μ‖ ≤ r₀ →
        StrictAntiOn (fun r => radialBregman Ut μ (r • n)) (Icc 0 (max 0 (inner ℝ n μ))) ∧
          StrictMonoOn (fun r => radialBregman Ut μ (r • n)) (Icc (max 0 (inner ℝ n μ)) r₀) := by
  have hd : Differentiable ℝ Ut := hC2.differentiable (by norm_num)
  have hc : ContDiff ℝ 1 (deriv Ut) := hC2.deriv'
  have hdd : Differentiable ℝ (deriv Ut) := hc.differentiable one_ne_zero
  have hz := evenDeriv Ut heven
  have hform := radialFormula Ut hd hz n hn
  have hm : StrictMonoOn (deriv Ut) (Icc 0 r₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuous.continuousOn
      (fun x hx => hpos x (interior_subset hx))
  constructor
  · rintro r ⟨hr, hr'⟩ μ μ' _ he hlt
    have hp : 0 < deriv Ut r := hz ▸ hm ⟨le_rfl, hr₀.le⟩ ⟨hr.le, hr'⟩ hr
    rw [hform μ r hr.le, hform μ' r hr.le, he]
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left (sub_lt_sub_right (neg_lt_neg_iff.mp hlt) r) hp) _
  intro μ hμ
  let a := inner ℝ n μ
  have ha : a ≤ r₀ := (real_inner_le_norm n μ).trans (by simpa [hn] using hμ)
  let F (r : ℝ) := Ut ‖μ‖ - Ut r - deriv Ut r * (a - r)
  have dF (r : ℝ) : HasDerivAt F (deriv (deriv Ut) r * (r - a)) r := by
    rw [show deriv (deriv Ut) r * (r - a) =
          -deriv Ut r - (deriv (deriv Ut) r * (a - r) + deriv Ut r * -1) by ring]
    exact ((hd r).hasDerivAt.const_sub (Ut ‖μ‖)).sub
      ((hdd r).hasDerivAt.mul ((hasDerivAt_id' r).const_sub a))
  have hct : Continuous F := continuous_iff_continuousAt.mpr fun r => (dF r).continuousAt
  have hneg : StrictAntiOn F (Icc 0 (max 0 a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hct.continuousOn
    intro r hr
    rw [interior_Icc] at hr
    have hl := (lt_max_iff.mp hr.2).resolve_left hr.1.not_gt
    rw [(dF r).deriv]
    exact mul_neg_of_pos_of_neg (hpos _ ⟨hr.1.le, hl.le.trans ha⟩) (sub_neg.mpr hl)
  have hinc : StrictMonoOn F (Icc (max 0 a) r₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hct.continuousOn
    intro r hr
    rw [interior_Icc] at hr
    rw [(dF r).deriv]
    exact mul_pos (hpos _ ⟨(le_max_left _ _).trans hr.1.le, hr.2.le⟩)
      (sub_pos.mpr ((le_max_right _ _).trans_lt hr.1))
  constructor
  · intro r hr s hs hrs
    dsimp only
    rw [hform μ r hr.1, hform μ s hs.1]
    exact hneg hr hs hrs
  · intro r hr s hs hrs
    dsimp only
    rw [hform μ r ((le_max_left _ _).trans hr.1), hform μ s ((le_max_left _ _).trans hs.1)]
    exact hinc hr hs hrs
