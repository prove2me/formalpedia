-- Prove2me | solution 1 for Noba2018.Periodic.deterministicProfile
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:31:59.801613+00:00
-- url     : https://prove2.me/submissions/f190f35e-f061-4d95-9b3e-0eb907ab6246

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology Interval
noncomputable section
set_option autoImplicit false

private theorem expSegment (k : ℝ) (hk : k ≠ 0) (b : ℝ) :
    (∫ y in (0:ℝ)..b, Real.exp (k*y)) = (Real.exp (k*b)-1)/k := by
  have hd (y : ℝ) : HasDerivAt (fun z : ℝ => Real.exp (k*z)/k) (Real.exp (k*y)) y := by
    have H := (((hasDerivAt_id y).const_mul k).exp).div_const k
    simpa [id_eq, mul_div_cancel_right₀ _ hk] using H
  have Hc : Continuous (fun z : ℝ => Real.exp (k*z)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Hc.intervalIntegrable 0 b)]
  simp [sub_div]

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r) (hc : 0 < L.c)
    (W V : ℝ → ℝ)
    (hW : ∀ x ≥ 0, W x = Real.exp ((q/L.c)*x)/L.c)
    (hV : ∀ x ≥ 0, V x = Real.exp (((q+r)/L.c)*x)/L.c)
    (hθ : phi L (q+r) = (q+r)/L.c) :
    ∀ x ≥ 0, profile L q r W V 0 x = r/(q+r)*(x+L.c/q) := by
  let c := L.c
  let a := q/c
  let d := (q+r)/c
  let k := r/c
  have hc' : c ≠ 0 := hc.ne'
  have hqr : q+r ≠ 0 := (add_pos hq hr).ne'
  have hk : k ≠ 0 := div_ne_zero hr.ne' hc'
  have hd : d ≠ 0 := div_ne_zero hqr hc'
  have hda : a+k = d := by dsimp [a,k,d]; ring
  have hCV (x : ℝ) (hx : 0 ≤ x) : W x + r*Noba2018.Periodic.convolution W V 0 x = V x := by
    rcases hx.eq_or_lt with rfl | hx
    · simp [Noba2018.Periodic.convolution, hW 0 le_rfl, hV 0 le_rfl]
    have hI : (∫ y in (0:ℝ)..x, V y*W (x-y)) =
        Real.exp (a*x)/c^2 * (∫ y in (0:ℝ)..x, Real.exp (k*y)) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx.le] at hy
      change V y*W (x-y) = Real.exp (a*x)/c^2 * Real.exp (k*y)
      rw [hV y hy.1,hW (x-y) (sub_nonneg.mpr hy.2)]
      change Real.exp (d*y)/c*(Real.exp (a*(x-y))/c) =
        Real.exp (a*x)/c^2 * Real.exp (k*y)
      have he : Real.exp (d*y)*Real.exp (a*(x-y)) =
          Real.exp (a*x)*Real.exp (k*y) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [← hda]
        ring
      rw [div_mul_div_comm, he, pow_two]
      ring
    have hexp : Real.exp (a*x)*Real.exp (k*x) = Real.exp (d*x) := by
      rw [← Real.exp_add, ← add_mul, hda]
    unfold Noba2018.Periodic.convolution
    rw [if_neg (not_le_of_gt hx),sub_zero,hI,expSegment k hk x,hW x hx.le,hV x hx.le]
    change Real.exp (a*x)/c+r*(Real.exp (a*x)/c^2 * ((Real.exp (k*x)-1)/k)) =
      Real.exp (d*x)/c
    rw [← hexp]
    dsimp [k]
    field_simp [hc',hr.ne'] <;> ring
  have hbar (x : ℝ) (hx : 0 ≤ x) :
      Wbar V x = (Real.exp (d*x)-1)/(q+r) := by
    unfold Wbar
    have he : (∫ y in (0:ℝ)..x, V y) =
        ∫ y in (0:ℝ)..x, Real.exp (d*y)/c := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hx] at hy
      exact hV y hy.1
    rw [he, intervalIntegral.integral_div, expSegment d hd x]
    dsimp [d]
    field_simp [hc',hqr] <;> ring
  have hdouble (x : ℝ) (hx : 0 ≤ x) :
      Wdouble V x = ((Real.exp (d*x)-1)/d-x)/(q+r) := by
    unfold Wdouble Wbar
    change (∫ y in (0:ℝ)..x, Wbar V y) = _
    let F : ℝ → ℝ := fun y => ((Real.exp (d*y)-1)/d-y)/(q+r)
    let f : ℝ → ℝ := fun y => (Real.exp (d*y)-1)/(q+r)
    have hDF (y : ℝ) : HasDerivAt F (f y) y := by
      have hE := (((hasDerivAt_id y).const_mul d).exp.sub_const 1).div_const d
      have he' : HasDerivAt (fun z : ℝ => (Real.exp (d*z)-1)/d) (Real.exp (d*y)) y := by
        simpa [id_eq, mul_div_cancel_right₀ _ hd] using hE
      exact ((he'.sub (hasDerivAt_id y)).div_const (q+r))
    have hfc : Continuous f := ((Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).sub continuous_const).div_const _
    calc
      _ = ∫ y in (0:ℝ)..x, f y := by
        apply intervalIntegral.integral_congr
        intro y hy
        rw [uIcc_of_le hx] at hy
        exact hbar y hy.1
      _ = F x - F 0 := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => hDF y) (hfc.intervalIntegrable 0 x)
      _ = _ := by simp [F]
  have hg0 : g L q r W 0 = q/c := by
    have hz0 : Ztilt L q r W 0 = 1 := by
      simp [Ztilt, AvramDividend.Penalty2015.exponentialScale]
    unfold g
    rw [hz0, hW 0 le_rfl, hθ]
    simp only [mul_zero,Real.exp_zero,mul_one]
    rw [mul_one_div, ← sub_div, add_sub_cancel_right]
  intro x hx
  unfold profile
  simp only [sub_zero]
  rw [hCV x hx, hV x hx, hW 0 le_rfl,hbar x hx,hdouble x hx,hg0,hθ]
  simp only [mul_zero,Real.exp_zero]
  change r*(Real.exp (d*x)/c-r*(1/c)*((Real.exp (d*x)-1)/(q+r))) /
      (d*(q/c))-r*(((Real.exp (d*x)-1)/d-x)/(q+r)) = r/(q+r)*(x+c/q)
  generalize he : Real.exp (d*x) = E
  dsimp [d]
  field_simp [hc',hqr,hq.ne'] <;> ring

#print axioms solution
