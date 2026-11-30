-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiff_periodic_log
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-28T10:44:57.141496+00:00
-- url     : https://prove2.me/submissions/17487e4f-75ff-4ca9-b887-10e76571131e

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv



/-! A smooth periodic logarithm of a smooth loop in `ℂ \ {0}` whose angle returns. -/
namespace FiniteEnergyPlane

open scoped Real ContDiff

theorem exists_contDiff_periodic_log_aux (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hper : Function.Periodic ψ 1) (hne : ∀ t, ψ t ≠ 0) (α : ℝ → ℝ) (hα : Continuous α)
    (hpol : ∀ t, ψ t = (‖ψ t‖ : ℂ) * Complex.exp ((α t : ℂ) * Complex.I)) (h01 : α 1 = α 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ Function.Periodic L 1 ∧ ∀ t, Complex.exp (L t) = ψ t := by
  have hdψ : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.1 hψ).2
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  set g : ℝ → ℂ := fun s => deriv ψ s * (ψ s)⁻¹ with hgdef
  have hg : ContDiff ℝ ∞ g := hdψ.mul (hψ.inv hne)
  have hgc : Continuous g := hg.continuous
  set L : ℝ → ℂ := fun t => Complex.log (ψ 0) + ∫ s in (0 : ℝ)..t, g s with hLdef
  have hLd : ∀ t, HasDerivAt L (g t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hgc.intervalIntegrable _ _)
      (hgc.stronglyMeasurableAtFilter _ _) hgc.continuousAt).const_add _
  have hLdiff : Differentiable ℝ L := fun t => (hLd t).differentiableAt
  have hLderiv : deriv L = g := funext fun t => (hLd t).deriv
  have hL : ContDiff ℝ ∞ L := contDiff_infty_iff_deriv.2 ⟨hLdiff, hLderiv ▸ hg⟩
  -- `exp L = ψ`
  have hexp : ∀ t, Complex.exp (L t) = ψ t := by
    let F : ℝ → ℂ := fun t => ψ t * Complex.exp (-L t)
    have hF : ∀ t, HasDerivAt F 0 t := by
      intro t
      have h := (hψd t).hasDerivAt.mul ((hLd t).neg.cexp)
      have hψψ : ψ t * (ψ t)⁻¹ = 1 := mul_inv_cancel₀ (hne t)
      exact h.congr_deriv (by
        simp only [hgdef]
        linear_combination (-(deriv ψ t * Complex.exp (-L t))) * hψψ)
    have hc : ∀ t, F t = F 0 := fun t =>
      is_const_of_deriv_eq_zero (fun x => (hF x).differentiableAt) (fun x => (hF x).deriv) t 0
    intro t
    have h0 : F 0 = 1 := by
      simp only [F, hLdef, intervalIntegral.integral_same, add_zero, Complex.exp_neg,
        Complex.exp_log (hne 0)]
      exact mul_inv_cancel₀ (hne 0)
    have := (hc t).trans h0
    simp only [F, Complex.exp_neg] at this
    have hE : Complex.exp (L t) ≠ 0 := Complex.exp_ne_zero _
    field_simp at this
    exact this.symm
  -- the imaginary part follows the angle up to a constant multiple of `2π`
  set q : ℝ → ℝ := fun t => (L t).im - α t with hqdef
  have hqc : Continuous q := (Complex.continuous_im.comp hL.continuous).sub hα
  have hq : ∀ t, ∃ n : ℤ, q t = 2 * π * n := by
    intro t
    have h1 := hexp t
    rw [hpol t] at h1
    have hre : ‖ψ t‖ = Real.exp (L t).re := by rw [← hexp t, Complex.norm_exp]
    have hsplit : Complex.exp (L t) =
        (Real.exp (L t).re : ℂ) * Complex.exp (((L t).im : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      exact (Complex.re_add_im (L t)).symm
    rw [hsplit, hre] at h1
    have hpos : (Real.exp (L t).re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    have h2 := mul_left_cancel₀ hpos h1
    have h3 : Complex.exp ((q t : ℂ) * Complex.I) = 1 := by
      simp only [hqdef, Complex.ofReal_sub, sub_mul, Complex.exp_sub, h2]
      exact div_self (Complex.exp_ne_zero _)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h3
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    simp at this
    linarith
  have hq01 : q 1 = q 0 := by
    obtain ⟨n0, hn0⟩ := hq 0
    obtain ⟨n1, hn1⟩ := hq 1
    rcases lt_trichotomy n0 n1 with h | h | h
    · exfalso
      have hle : q 0 + π ≤ q 1 := by
        rw [hn0, hn1]
        have : (n0 : ℝ) + 1 ≤ n1 := by exact_mod_cast h
        nlinarith [Real.pi_pos]
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one) hqc.continuousOn
        ⟨by linarith [Real.pi_pos], hle⟩
      obtain ⟨m, hm⟩ := hq t
      have : (2 * ((m : ℝ) - n0)) = 1 := by
        have := ht.symm.trans hm
        rw [hn0] at this
        nlinarith [Real.pi_pos]
      have : (2 * (m - n0) : ℤ) = 1 := by exact_mod_cast this
      omega
    · rw [hn0, hn1, h]
    · exfalso
      have hle : q 1 ≤ q 0 - π := by
        rw [hn0, hn1]
        have : (n1 : ℝ) + 1 ≤ n0 := by exact_mod_cast h
        nlinarith [Real.pi_pos]
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (zero_le_one) hqc.continuousOn
        ⟨hle, by linarith [Real.pi_pos]⟩
      obtain ⟨m, hm⟩ := hq t
      have : (2 * ((m : ℝ) - n0)) = -1 := by
        have := ht.symm.trans hm
        rw [hn0] at this
        nlinarith [Real.pi_pos]
      have : (2 * (m - n0) : ℤ) = -1 := by exact_mod_cast this
      omega
  have hL01 : L 1 = L 0 := by
    apply Complex.ext
    · have h1 : Real.exp (L 1).re = Real.exp (L 0).re := by
        rw [← Complex.norm_exp, ← Complex.norm_exp, hexp, hexp, show (1 : ℝ) = 0 + 1 by ring,
          hper 0]
      exact Real.exp_injective h1
    · have := hq01
      simp only [hqdef, h01] at this
      linarith
  -- periodicity
  have hgper : Function.Periodic g 1 := by
    intro t
    have hd : deriv ψ (t + 1) = deriv ψ t := by
      have : deriv (fun x => ψ (x + 1)) t = deriv ψ (t + 1) := deriv_comp_add_const _ _ _
      rw [← this]
      congr 1
      funext x
      exact hper x
    simp only [hgdef, hd, hper t]
  refine ⟨L, hL, fun t => ?_, hexp⟩
  have hP : ∀ t, HasDerivAt (fun t => L (t + 1) - L t) 0 t := by
    intro t
    have h := ((hLd (t + 1)).comp_add_const t 1).sub (hLd t)
    rw [hgper t, sub_self] at h
    exact h
  have := is_const_of_deriv_eq_zero (fun x => (hP x).differentiableAt) (fun x => (hP x).deriv) t 0
  simp only [zero_add, hL01, sub_self] at this
  exact sub_eq_zero.1 this

end FiniteEnergyPlane

open FiniteEnergyPlane

open scoped Real ContDiff

theorem solution (ψ : ℝ → ℂ) (hψ : ContDiff ℝ ∞ ψ)
    (hper : Function.Periodic ψ 1) (hne : ∀ t, ψ t ≠ 0) (α : ℝ → ℝ) (hα : Continuous α)
    (hpol : ∀ t, ψ t = (‖ψ t‖ : ℂ) * Complex.exp ((α t : ℂ) * Complex.I)) (h01 : α 1 = α 0) :
    ∃ L : ℝ → ℂ, ContDiff ℝ ∞ L ∧ Function.Periodic L 1 ∧ ∀ t, Complex.exp (L t) = ψ t :=
  exists_contDiff_periodic_log_aux ψ hψ hper hne α hα hpol h01
