-- Prove2me | solution 1 for TwoAssumptions.hamilton_single_dof
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:12:28.245929+00:00
-- url     : https://prove2.me/submissions/7edbff1d-eb11-4347-a8bc-d70321811d35

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open scoped ContDiff
namespace TwoAssumptions

theorem _root_.solution (u v : ℝ → ℝ → ℝ)
    (hu : ContDiff ℝ 1 (fun z : ℝ × ℝ => u z.1 z.2))
    (hv : ContDiff ℝ 1 (fun z : ℝ × ℝ => v z.1 z.2))
    (hdiv : ∀ q p, fderiv ℝ (fun q' => u q' p) q 1 + fderiv ℝ (fun p' => v q p') p 1 = 0) :
    ∃ H : ℝ → ℝ → ℝ,
      (∀ q p, fderiv ℝ (fun p' => H q p') p 1 = u q p) ∧
      (∀ q p, fderiv ℝ (fun q' => H q' p) q 1 = -v q p)  := by
  have hasq : ∀ V : ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ => V z.1 z.2) → ∀ q p,
      HasDerivAt (fun q' => V q' p) (fderiv ℝ (fun z : ℝ × ℝ => V z.1 z.2) (q, p) ((1:ℝ), (0:ℝ))) q := by
    intro V hV q p
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => V z.1 z.2)
        (fderiv ℝ (fun z : ℝ × ℝ => V z.1 z.2) (q, p)) (q, p) :=
      ((hV.differentiable (by norm_num)) (q, p)).hasFDerivAt
    have h2 : HasDerivAt (fun q' : ℝ => ((q', p) : ℝ × ℝ)) ((1:ℝ), (0:ℝ)) q :=
      (hasDerivAt_id q).prodMk (hasDerivAt_const q p)
    exact h1.comp_hasDerivAt q h2
  have hasp : ∀ V : ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ => V z.1 z.2) → ∀ q p,
      HasDerivAt (fun p' => V q p') (fderiv ℝ (fun z : ℝ × ℝ => V z.1 z.2) (q, p) ((0:ℝ), (1:ℝ))) p := by
    intro V hV q p
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => V z.1 z.2)
        (fderiv ℝ (fun z : ℝ × ℝ => V z.1 z.2) (q, p)) (q, p) :=
      ((hV.differentiable (by norm_num)) (q, p)).hasFDerivAt
    have h2 : HasDerivAt (fun p' : ℝ => ((q, p') : ℝ × ℝ)) ((0:ℝ), (1:ℝ)) p :=
      (hasDerivAt_const p q).prodMk (hasDerivAt_id p)
    exact h1.comp_hasDerivAt p h2
  have hcont : ∀ V : ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ => V z.1 z.2) → ∀ w : ℝ × ℝ,
      Continuous (fun z : ℝ × ℝ => fderiv ℝ (fun z : ℝ × ℝ => V z.1 z.2) z w) := by
    intro V hV w
    exact (hV.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hVc : ∀ V : ℝ → ℝ → ℝ, ContDiff ℝ 1 (fun z : ℝ × ℝ => V z.1 z.2) → Continuous (fun z : ℝ × ℝ => V z.1 z.2) :=
    fun V hV => hV.continuous
  refine ⟨fun q p => (∫ s in (0:ℝ)..p, u q s) - ∫ r in (0:ℝ)..q, v r 0, ?_, ?_⟩
  · intro q p
    have hc : Continuous (fun s => u q s) := (hVc u hu).comp (Continuous.prodMk continuous_const continuous_id)
    have hd := (hc.integral_hasStrictDerivAt 0 p).hasDerivAt.sub_const (∫ r in (0:ℝ)..q, v r 0)
    rw [fderiv_apply_one_eq_deriv]
    exact hd.deriv
  · intro q p
    have hcq := hcont u hu ((1:ℝ), (0:ℝ))
    obtain ⟨C, hC⟩ := ((isCompact_closedBall q 1).prod (isCompact_uIcc (a := (0:ℝ)) (b := p))).exists_bound_of_continuousOn hcq.continuousOn
    have hF : HasDerivAt (fun x => ∫ t in (0:ℝ)..p, u x t)
        (∫ t in (0:ℝ)..p, fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) (q, t) ((1:ℝ), (0:ℝ))) q := by
      refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun x t => u x t) (F' := fun x t => fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) (x, t) ((1:ℝ), (0:ℝ)))
        (s := Metric.ball q 1) (bound := fun _ => C) (Metric.ball_mem_nhds q one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
      · refine Filter.Eventually.of_forall (fun x => ?_)
        exact ((hVc u hu).comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
      · exact (((hVc u hu).comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _)
      · exact (hcq.comp (Continuous.prodMk continuous_const continuous_id)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall (fun t ht x hx => ?_)
        exact hC (x, t) ⟨Metric.ball_subset_closedBall hx, Set.uIoc_subset_uIcc ht⟩
      · exact intervalIntegrable_const
      · exact Filter.Eventually.of_forall (fun t ht x hx => hasq u hu x t)
    have hG : HasDerivAt (fun q' => ∫ r in (0:ℝ)..q', v r 0) (v q 0) q :=
      (((hVc v hv).comp (Continuous.prodMk continuous_id continuous_const)).integral_hasStrictDerivAt 0 q).hasDerivAt
    have hH := hF.sub hG
    show fderiv ℝ (fun q' => (∫ s in (0:ℝ)..p, u q' s) - ∫ r in (0:ℝ)..q', v r 0) q 1 = _
    rw [fderiv_apply_one_eq_deriv]
    have hH' : HasDerivAt (fun q' => (∫ s in (0:ℝ)..p, u q' s) - ∫ r in (0:ℝ)..q', v r 0) _ q := hH
    rw [hH'.deriv]
    have hvt : ∀ t, fderiv ℝ (fun z : ℝ × ℝ => u z.1 z.2) (q, t) ((1:ℝ), (0:ℝ)) =
        - fderiv ℝ (fun z : ℝ × ℝ => v z.1 z.2) (q, t) ((0:ℝ), (1:ℝ)) := by
      intro t
      have := hdiv q t
      rw [fderiv_apply_one_eq_deriv, fderiv_apply_one_eq_deriv, (hasq u hu q t).deriv, (hasp v hv q t).deriv] at this
      linarith
    have hint : ∫ t in (0:ℝ)..p, fderiv ℝ (fun z : ℝ × ℝ => v z.1 z.2) (q, t) ((0:ℝ), (1:ℝ)) = v q p - v q 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasp v hv q t) ?_
      exact ((hcont v hv ((0:ℝ), (1:ℝ))).comp (Continuous.prodMk continuous_const continuous_id)).intervalIntegrable _ _
    simp_rw [hvt]
    rw [intervalIntegral.integral_neg, hint]
    ring


end TwoAssumptions
