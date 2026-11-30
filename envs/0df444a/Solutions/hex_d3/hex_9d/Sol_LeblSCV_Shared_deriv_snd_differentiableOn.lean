-- Prove2me | solution 1 for LeblSCV.Shared.deriv_snd_differentiableOn
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T10:08:46.668806+00:00
-- url     : https://prove2.me/submissions/839ef6e5-b5c3-4046-802e-8ebf33a88869

import Mathlib
import Theorems.hex_64.hex_02.Thm_LeblSCV_Shared_circleIntegral_differentiableOn_of_param


namespace F2Aux

open MeasureTheory Metric Filter Topology Set Real

lemma circleIntegral_shift (F : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∮ z in C(c, R), F z) = ∮ z in C(0, R), F (c + z) := by
  simp only [circleIntegral, deriv_circleMap]
  congr 1
  funext θ
  simp [circleMap]

/-- The partial derivative in the last variable of a holomorphic function of `(x, w)` is
holomorphic. -/
theorem deriv_snd_differentiableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set (E × ℂ)} (hU : IsOpen U) {f : E × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun p : E × ℂ => deriv (fun w => f (p.1, w)) p.2) U := by
  intro p0 hp0
  apply DifferentiableAt.differentiableWithinAt
  obtain ⟨r2, hr2, hsub⟩ := Metric.isOpen_iff.1 hU p0 hp0
  set r : ℝ := r2 / 2 with hr_def
  have hr : 0 < r := by positivity
  have hin : ∀ p ∈ ball p0 r, ∀ z ∈ closedBall p.2 r, (p.1, z) ∈ U := by
    intro p hp z hz
    apply hsub
    rw [mem_ball, Prod.dist_eq] at hp ⊢
    have h1 := (max_lt_iff.1 hp).1
    have h2 := (max_lt_iff.1 hp).2
    rw [mem_closedBall] at hz
    refine max_lt (by simpa using h1.trans (by rw [hr_def]; linarith)) ?_
    calc dist z p0.2 ≤ dist z p.2 + dist p.2 p0.2 := dist_triangle _ _ _
      _ < r + r := by linarith
      _ = r2 := by rw [hr_def]; ring
  set F : E × ℂ → ℂ → ℂ := fun p σ => (1 / σ ^ 2) * f (p.1, p.2 + σ) with hF
  have hrepr : ∀ p ∈ ball p0 r, deriv (fun w => f (p.1, w)) p.2 =
      (2 * π * Complex.I)⁻¹ * ∮ σ in C(0, r), F p σ := by
    intro p hp
    have hd : DifferentiableOn ℂ (fun w => f (p.1, w)) (closedBall p.2 r) :=
      hf.comp (f := fun w => (p.1, w)) (by fun_prop) (fun z hz => hin p hp z hz)
    have := hd.deriv_eq_smul_circleIntegral hr
    rw [circleIntegral_shift] at this
    simp only [add_sub_cancel_left, smul_eq_mul] at this
    rw [hF]; simp only
    rw [this]
    have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  have habs : |r| = r := abs_of_pos hr
  have hjoint : ContinuousOn (fun q : (E × ℂ) × ℂ => F q.1 q.2) (ball p0 r ×ˢ sphere 0 |r|) := by
    rw [habs]
    refine ContinuousOn.mul ?_ ?_
    · refine (continuousOn_const.div (continuousOn_snd.pow 2) fun q hq => ?_)
      have := hq.2; simp only [mem_sphere_iff_norm, sub_zero] at this
      exact pow_ne_zero _ (by intro h; rw [h, norm_zero] at this; linarith)
    · refine hf.continuousOn.comp (f := fun q : (E × ℂ) × ℂ => (q.1.1, q.1.2 + q.2))
        (by fun_prop) fun q hq => hin q.1 hq.1 _ ?_
      have := hq.2; simp only [mem_sphere_iff_norm, sub_zero] at this
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, this]
  have hsep : ∀ σ ∈ sphere (0 : ℂ) |r|, DifferentiableOn ℂ (fun p => F p σ) (ball p0 r) := by
    intro σ hσ
    rw [habs] at hσ
    refine DifferentiableOn.const_mul ?_ _
    refine hf.comp (f := fun p : E × ℂ => (p.1, p.2 + σ)) (by fun_prop) fun p hp => hin p hp _ ?_
    simp only [mem_sphere_iff_norm, sub_zero] at hσ
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hσ]
  have hD := (LeblSCV.Shared.circleIntegral_differentiableOn_of_param isOpen_ball hjoint hsep).const_mul
    (2 * π * Complex.I)⁻¹
  have hD' : DifferentiableOn ℂ (fun p : E × ℂ => deriv (fun w => f (p.1, w)) p.2) (ball p0 r) :=
    hD.congr fun p hp => hrepr p hp
  exact hD'.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))

end F2Aux

theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {U : Set (E × ℂ)} (hU : IsOpen U) {f : E × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (fun p : E × ℂ => deriv (fun w => f (p.1, w)) p.2) U :=
  F2Aux.deriv_snd_differentiableOn hU hf
