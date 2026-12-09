-- Prove2me | solution 1 for Noba2021.Bridges.finiteJumpTimeLipschitzStep
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:30:55.453602+00:00
-- url     : https://prove2.me/submissions/8513666c-c05b-4fea-8262-82e1f61c22ed

import Theorems.hex_ce.hex_9c.Thm_Noba2021_Bridges_compoundPoissonProbabilitySeries
import Theorems.hex_f4.hex_17.Thm_Noba2021_Bridges_compoundPoissonSeriesPayoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (ν J : Measure ℝ) [IsFiniteMeasure ν] [IsProbabilityMeasure J]
    (hν : Integrable (fun z : ℝ => z) ν) (t : ℝ≥0)
    (hJ : ∀ ξ : ℝ, charFun J ξ =
      Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, Complex.exp ((↑(ξ*z):ℂ)*Complex.I)-1 ∂ν)))
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (x : ℝ) :
    Integrable (fun z => w (x+z)) J ∧
    |(∫ z, w (x+z) ∂J)-w x-(t:ℝ)*(∫ z, w (x+z)-w x ∂ν)| ≤
      2*(L:ℝ)*(ν univ).toReal*(∫ z, |z| ∂ν)*(t:ℝ)^2 := by
  by_cases hn : ν univ=0
  · have hν0 : ν=0 := Measure.measure_univ_eq_zero.mp hn
    have H : J=Measure.dirac 0 := by
      apply Measure.ext_of_charFun
      funext ξ
      rw [hJ,hν0,integral_zero_measure,mul_zero,Complex.exp_zero,charFun_dirac]
      simp
    rw [H,hν0]
    refine ⟨integrable_dirac (by simp),?_⟩
    rw [integral_dirac]
    simp
  let m := (ν univ).toNNReal
  let μ : Measure ℝ := (ν univ)⁻¹ • ν
  let r := t*m
  have hm : (m:ℝ)>0 := ENNReal.toReal_pos hn (measure_ne_top ν _)
  have hmf : ((m:ℝ≥0∞):ℝ≥0∞)=ν univ := ENNReal.coe_toNNReal (measure_ne_top ν _)
  have hfin : (ν univ)⁻¹≠⊤ := ENNReal.inv_ne_top.mpr hn
  letI : IsProbabilityMeasure μ := ⟨by
    simp only [μ,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hn (measure_ne_top ν _)]⟩
  have hμ : Integrable (fun z : ℝ => z) μ := hν.smul_measure hfin
  let W : ℕ → Measure ℝ := fun n => Nat.rec (Measure.dirac 0) (fun _ m => m∗μ) n
  let N (n : ℕ) := ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) • W n
  let J' := Measure.sum N
  obtain ⟨hP,hExp⟩ := Noba2021.Bridges.compoundPoissonProbabilitySeries μ r
  letI : IsProbabilityMeasure J' := hP
  have hEq : J=J' := by
    apply Measure.ext_of_charFun
    funext ξ
    let G (z : ℝ) := Complex.exp ((↑(ξ*z):ℂ)*Complex.I)
    have hG : Integrable G ν := Integrable.of_bound (by unfold G; fun_prop) 1
      (Eventually.of_forall (fun z => by unfold G; rw [Complex.norm_exp]; simp))
    have hC : charFun μ ξ=(↑((m:ℝ)⁻¹):ℂ)*(∫ z, G z ∂ν) := by
      rw [charFun_apply_real]
      have hF : (fun z : ℝ => Complex.exp ((ξ:ℂ)*(z:ℂ)*Complex.I))=G :=
        funext (fun z => by simp [G,Complex.ofReal_mul])
      rw [hF]
      change (∫ z, G z ∂((ν univ)⁻¹ • ν))=_
      rw [integral_smul_measure,ENNReal.toReal_inv,Complex.real_smul]
      rfl
    have hG' : (∫ z, G z-1 ∂ν)=(∫ z, G z ∂ν)-(m:ℂ) := by
      have H := integral_sub hG (integrable_const (1:ℂ))
      change (∫ z, G z-1 ∂ν)=_ at H
      rw [H,integral_const,measureReal_def,Complex.real_smul,mul_one]
      rfl
    rw [hJ,hExp,hC]
    change Complex.exp ((↑(t:ℝ):ℂ)*(∫ z, G z-1 ∂ν))=_
    rw [hG']
    congr 1
    have hc : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
    push_cast
    dsimp [r]
    push_cast
    field_simp [hc] <;> ring
  have hPay := Noba2021.Bridges.compoundPoissonSeriesPayoff μ hμ r w L hw x
  dsimp only at hPay
  change Integrable (fun z => w (x+z)) J' ∧
    |(∫ z, w (x+z) ∂J')-w x-(r:ℝ)*(∫ z, w (x+z)-w x ∂μ)| ≤ _ at hPay
  rw [← hEq] at hPay
  have hR : (r:ℝ)=(t:ℝ)*(m:ℝ) := rfl
  have hI (f : ℝ → ℝ) : (∫ z, f z ∂μ)=((m:ℝ)⁻¹)*(∫ z, f z ∂ν) := by
    unfold μ
    rw [integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul]
    rfl
  have H := hPay.2
  rw [hR,hI,hI] at H
  have hc : (m:ℝ)≠0 := hm.ne'
  have he (v : ℝ) : (t:ℝ)*(m:ℝ)*((m:ℝ)⁻¹*v)=(t:ℝ)*v := by field_simp [hc]
  rw [he] at H
  refine ⟨hPay.1,H.trans_eq ?_⟩
  change 2*((L:ℝ)*((m:ℝ)⁻¹*∫ z, |z| ∂ν))*((t:ℝ)*(m:ℝ))^2 = _
  change _ = 2*(L:ℝ)*(m:ℝ)*(∫ z, |z| ∂ν)*(t:ℝ)^2
  field_simp [hc] <;> ring
