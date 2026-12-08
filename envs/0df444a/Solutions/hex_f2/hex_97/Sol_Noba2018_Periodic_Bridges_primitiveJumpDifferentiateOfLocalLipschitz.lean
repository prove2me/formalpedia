-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.primitiveJumpDifferentiateOfLocalLipschitz
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:40:28.320361+00:00
-- url     : https://prove2.me/submissions/23570f5c-70b5-4632-8c28-6a8dbc6fa642

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
open MeasureTheory Set Filter AvramDividend.Classical
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (U A : ℝ → ℝ)
    (hUm : Measurable U) (hAm : Measurable A)
    (hU : ∀ t ≠ 0, HasDerivAt U (A t) t) (x : ℝ) (hx : 0 < x)
    (hAx : HasDerivAt A (deriv A x) x)
    (hAtom : μ { -x } = 0)
    (S : Set ℝ) (hS : S ∈ 𝓝 x) (B : ℝ → ℝ) (hBI : Integrable B μ)
    (hLip : ∀ᵐ z ∂μ, LipschitzOnWith (Real.nnabs (B z))
      (fun t => SpectrallyNegativeLevy.generatorIntegrand U t z) S)
    (hUjump : Integrable (SpectrallyNegativeLevy.generatorIntegrand U x) μ) :
    Integrable (SpectrallyNegativeLevy.generatorIntegrand A x) μ ∧
    HasDerivAt (fun t => ∫ z, SpectrallyNegativeLevy.generatorIntegrand U t z ∂μ)
      (∫ z, SpectrallyNegativeLevy.generatorIntegrand A x z ∂μ) x := by
  let J := SpectrallyNegativeLevy.generatorIntegrand
  have hm (F : ℝ → ℝ) (hF : Measurable F) (t : ℝ) :
      AEStronglyMeasurable (J F t) μ := by
    have hI : Measurable ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ)) :=
      (show Measurable (1 : ℝ → ℝ) from measurable_const).indicator measurableSet_Ioo
    exact (((hF.comp (measurable_const.add measurable_id)).sub measurable_const).sub
      ((measurable_const.mul measurable_id).mul hI)).aestronglyMeasurable
  have hD1 : HasDerivAt (deriv U) (deriv A x) x := by
    apply hAx.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact (hU t (show 0 < t from ht).ne').deriv
  have hBad : ∀ᵐ z ∂μ, z ≠ -x := by
    rw [ae_iff]
    simpa using hAtom
  have hDiff : ∀ᵐ z ∂μ, HasDerivAt (fun t => J U t z) (J A x z) x := by
    filter_upwards [hBad] with z hz
    have hxz : x+z ≠ 0 := by
      intro h
      exact hz (by linarith)
    have hS0 : HasDerivAt (fun t => U (t+z)) (A (x+z)) x := by
      have H := (hU (x+z) hxz).comp x ((hasDerivAt_id x).add_const z)
      simpa [Function.comp_def,id_eq,mul_one] using H
    exact (hS0.sub (hU x hx.ne')).sub
      ((hD1.mul_const z).mul_const ((Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ) z))
  exact hasDerivAt_integral_of_dominated_loc_of_lip hS
    (Eventually.of_forall (hm U hUm)) hUjump (hm A hAm x) hLip hBI hDiff
