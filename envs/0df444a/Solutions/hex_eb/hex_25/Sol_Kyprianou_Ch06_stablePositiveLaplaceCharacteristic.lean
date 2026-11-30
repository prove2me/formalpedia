-- Prove2me | solution 1 for Kyprianou.Ch06.stablePositiveLaplaceCharacteristic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:00:31.180954+00:00
-- url     : https://prove2.me/submissions/50d1e581-b91e-4fb1-8073-b6e3afc7b304

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    ∀ u : ℝ, charFun (P.map (X 1)) u =
      Complex.exp (((u : ℂ) * Complex.I) ^ (alpha : ℂ)) := by
  let Y := X 1
  have hY : Measurable Y := hX.1 1
  have hmg (r : ℝ) (hr : 0 ≤ r) :
      (∫ w, Real.exp (r * Y w) ∂P) = Real.exp (r ^ alpha) := by
    simpa [Y] using hStable 1 r hr
  have hInt (r : ℝ) (hr : 0 ≤ r) :
      Integrable (fun w => Real.exp (r * Y w)) P := by
    by_contra h
    exact Real.exp_ne_zero _ ((hmg r hr).symm.trans (integral_undef h))
  let U : Set ℂ := {z | 0 < z.re}
  have hsub : Ioi (0 : ℝ) ⊆ integrableExpSet Y P := fun r hr => hInt r hr.le
  have hF : AnalyticOnNhd ℂ (complexMGF Y P) U := by
    apply analyticOnNhd_complexMGF.mono
    intro z hz
    apply interior_mono hsub
    rw [isOpen_Ioi.interior_eq]
    exact hz
  let G : ℂ → ℂ := fun z => Complex.exp (Complex.exp (Complex.log z * (alpha : ℂ)))
  have hG : AnalyticOnNhd ℂ G U := by
    intro z hz
    have hz' : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hz)
    exact ((analyticAt_clog hz').mul analyticAt_const).cexp.cexp
  have hGr (z : ℂ) (hz : z ≠ 0) :
      G z = Complex.exp (z ^ (alpha : ℂ)) := by
    simp only [G, Complex.cpow_def_of_ne_zero hz]
  have hreal (r : ℝ) (hr : 0 < r) : complexMGF Y P (r : ℂ) = G (r : ℂ) := by
    rw [complexMGF_ofReal, hGr _ (by exact_mod_cast hr.ne')]
    change (↑(∫ w, Real.exp (r * Y w) ∂P) : ℂ) = _
    rw [hmg r hr.le, Complex.ofReal_exp, Complex.ofReal_cpow hr.le]
  have hU : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have htend : Tendsto (fun t : ℝ => ((1 + t : ℝ) : ℂ))
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhdsWithin (1 : ℂ) ({1}ᶜ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous (fun t : ℝ => ((1 + t : ℝ) : ℂ)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change ((1 + t : ℝ) : ℂ) ≠ 1
      intro he
      have he' : (1 + t : ℝ) = 1 := by exact_mod_cast he
      linarith [show 0 < t from ht]
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      complexMGF Y P ((1 + t : ℝ) : ℂ) = G ((1 + t : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hreal _ (by linarith [show 0 < t from ht])
  have hfreq : ∃ᶠ z in nhdsWithin (1 : ℂ) ({1}ᶜ),
      complexMGF Y P z = G z := htend.frequently hev.frequently
  have hEq := hF.eqOn_of_preconnected_of_frequently_eq hG hU
    (show (1 : ℂ) ∈ U from by simp [U]) hfreq
  intro u
  let z (r : ℝ) : ℂ := (r : ℂ) + (u : ℂ) * Complex.I
  have hzre (r : ℝ) : (z r).re = r := by simp [z, Complex.mul_re]
  let l := nhdsWithin (0 : ℝ) (Ioi 0)
  have hzt : Tendsto z l (nhds ((u : ℂ) * Complex.I)) := by
    have hc : Continuous z := by dsimp [z]; fun_prop
    simpa [z, l] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun r => complexMGF Y P (z r)) l
      (nhds (complexMGF Y P ((u : ℂ) * Complex.I))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => 1 + Real.exp (Y w))
    · exact Eventually.of_forall fun r => (show Measurable (fun w =>
        Complex.exp (z r * (Y w : ℂ))) by fun_prop).aestronglyMeasurable
    · have hsmall : ∀ᶠ r : ℝ in l, r < 1 :=
        nhdsWithin_le_nhds (eventually_lt_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hsmall] with r hr hr1
      exact Eventually.of_forall fun w => by
        change ‖Complex.exp (z r * (Y w : ℂ))‖ ≤ _
        rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero, hzre]
        by_cases hw : 0 ≤ Y w
        · have hh := Real.exp_le_exp.mpr (mul_le_of_le_one_left hw hr1.le)
          linarith
        · have hh := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonneg_of_nonpos (show 0 < r from hr).le (le_of_not_ge hw))
          linarith [Real.exp_pos (Y w)]
    · simpa using (integrable_const (1 : ℝ)).add (hInt 1 zero_le_one)
    · exact Eventually.of_forall fun w =>
        (Complex.continuous_exp.tendsto _).comp (hzt.mul_const (Y w : ℂ))
  have hc : ContinuousAt (fun v : ℂ => v ^ (alpha : ℂ)) ((u : ℂ) * Complex.I) :=
    Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by simp [Complex.mul_re]))
      (by simpa using (show 0 < alpha by linarith [hAlpha.1]))
  have hlim2 : Tendsto (fun r => Complex.exp (z r ^ (alpha : ℂ))) l
      (nhds (Complex.exp (((u : ℂ) * Complex.I) ^ (alpha : ℂ)))) :=
    (Complex.continuous_exp.tendsto _).comp (hc.tendsto.comp hzt)
  have heq : (fun r => complexMGF Y P (z r)) =ᶠ[l]
      (fun r => Complex.exp (z r ^ (alpha : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hz : z r ∈ U := by change 0 < (z r).re; rw [hzre]; exact hr
    have hn : z r ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_iff.mpr (Or.inl hz))
    exact (hEq hz).trans (hGr _ hn)
  rw [← complexMGF_mul_I hY.aemeasurable]
  exact tendsto_nhds_unique hlim (hlim2.congr' heq.symm)
