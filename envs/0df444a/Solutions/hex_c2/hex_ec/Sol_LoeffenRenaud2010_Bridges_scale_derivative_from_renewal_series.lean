-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.scale_derivative_from_renewal_series
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:47:26.709542+00:00
-- url     : https://prove2.me/submissions/1740b3f9-031a-4bd5-8cb9-00fe3b944d0f

import Theorems.hex_6c.hex_83.Thm_LoeffenRenaud2010_lemma22
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (f W : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hmeas : Measurable (fun x : ℝ => if 0 < x then f x else 0))
    (hLC : LoeffenRenaud2010.LogConvex f)
    (hbound : ∃ M : ℝ, ∀ x > (0 : ℝ), f x ≤ M)
    (hLaplace : ∃ l₀ : ℝ, ∀ l > l₀,
       IntegrableOn (fun x => Real.exp (-l*x) * f x) (Ioi 0))
    (hseries : ∀ x ≥ (0 : ℝ), c * W x = ∑' n : ℕ, LoeffenRenaud2010.renewalPower f n x) :
    ContDiffOn ℝ 1 W (Ioi 0) ∧ LoeffenRenaud2010.LogConvex (deriv W) := by
  obtain ⟨z,hz,hint⟩ := LoeffenRenaud2010.lemma22 f hmeas hLC hbound hLaplace
  have hzC : ContinuousOn z (Ioi 0) := by
    rcases hz with h0 | ⟨hpos,hlog⟩
    · exact continuousOn_const.congr (fun _ hx => h0 _ hx)
    · apply (Real.continuous_exp.comp_continuousOn (hlog.continuousOn isOpen_Ioi)).congr
      intro x hx
      exact (Real.exp_log (hpos x hx)).symm
  have hDeriv (x : ℝ) (hx : 0 < x) : HasDerivAt W (z x/c) x := by
    have H := ((intervalIntegral.integral_hasDerivAt_right
      (hint x hx.le).2.1 (hzC.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi x hx)
      (hzC.continuousAt (Ioi_mem_nhds hx))).const_add (1 : ℝ)).div_const c
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    change W y = (1 + ∫ s in (0 : ℝ)..y, z s) / c
    apply (eq_div_iff hc.ne').2
    simpa [mul_comm] using (hseries y hy.le).trans (hint y hy.le).2.2
  have hdc : ContinuousOn (deriv W) (Ioi 0) :=
    (hzC.div_const c).congr (fun x hx => (hDeriv x hx).deriv)
  refine ⟨?_,?_⟩
  · rw [contDiffOn_one_iff_derivWithin isOpen_Ioi.uniqueDiffOn]
    refine ⟨fun x hx => (hDeriv x hx).differentiableAt.differentiableWithinAt, hdc.congr ?_⟩
    intro x hx
    exact derivWithin_of_isOpen isOpen_Ioi hx
  · rcases hz with h0 | ⟨hpos,hlog⟩
    · exact Or.inl (fun x hx => by rw [(hDeriv x hx).deriv,h0 x hx,zero_div])
    · right
      refine ⟨fun x hx => by rw [(hDeriv x hx).deriv]; exact div_pos (hpos x hx) hc,?_⟩
      apply (hlog.add_const (-Real.log c)).congr
      intro x hx
      change Real.log (z x) + -Real.log c = Real.log (deriv W x)
      rw [(hDeriv x hx).deriv,Real.log_div (hpos x hx).ne' hc.ne',sub_eq_add_neg]
