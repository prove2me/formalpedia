-- Prove2me | solution 1 for InfoCausalityTLM.eq_A10
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T03:34:54.498003+00:00
-- url     : https://prove2.me/submissions/cd94f8b4-5ab5-488c-b7e8-f1e1d63c8e64

import Mathlib

theorem solution (ξ η : ℝ) (hξ : 0 < ξ) :
    Filter.Tendsto
      (fun e : ℝ => deriv (deriv (fun t : ℝ => (ξ + t * η) * Real.log (ξ + t * η))) e)
      (nhds 0) (nhds (η ^ 2 / ξ)) := by
  have inner_deriv (t : ℝ) : HasDerivAt (fun t : ℝ => ξ + t * η) η t := by
    simpa only [id, one_mul] using ((hasDerivAt_id t).mul_const η).const_add ξ
  -- `Real.log` is differentiable only away from 0, so the closed forms hold near `t = 0`.
  have arg_pos : ∀ᶠ t in nhds (0 : ℝ), 0 < ξ + t * η :=
    (inner_deriv 0).continuousAt.eventually (lt_mem_nhds (by simpa only [zero_mul, add_zero]))
  have first_deriv : deriv (fun t : ℝ => (ξ + t * η) * Real.log (ξ + t * η))
      =ᶠ[nhds 0] fun t => η * Real.log (ξ + t * η) + η := by
    filter_upwards [arg_pos] with t ht
    refine ((inner_deriv t).mul ((inner_deriv t).log ht.ne')).deriv.trans ?_
    rw [mul_div_cancel₀ η ht.ne']
  have second_deriv : deriv (deriv (fun t : ℝ => (ξ + t * η) * Real.log (ξ + t * η)))
      =ᶠ[nhds 0] fun t => η ^ 2 / (ξ + t * η) := by
    -- Differentiating again at `t` needs the first closed form on a neighbourhood of `t`.
    filter_upwards [arg_pos, first_deriv.eventually_nhds] with t ht hd
    rw [Filter.EventuallyEq.deriv_eq hd,
      ((((inner_deriv t).log ht.ne').const_mul η).add_const η).deriv]
    field_simp
  have closed_form_continuous : ContinuousAt (fun t : ℝ => η ^ 2 / (ξ + t * η)) 0 :=
    continuousAt_const.div (inner_deriv 0).continuousAt
      (by simpa only [zero_mul, add_zero] using hξ.ne')
  simpa only [zero_mul, add_zero] using closed_form_continuous.tendsto.congr' second_deriv.symm
