-- Prove2me | solution 1 for eventualCappedFactorisationsGiveExponentialMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T06:10:38.101609+00:00
-- url     : https://prove2.me/submissions/a81e7db3-795c-4122-8e87-15d4f7dfa6d6

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem exponentOfCappedValueDominatedByLaplaceDeficitV1
    (x C : ℝ) (hx : 0 ≤ x) (hC : 0 ≤ C) :
    Real.exp (min x C) ≤ 1 + Real.exp C*(1-Real.exp (-x)) := by
  let y := min x C
  have hy0 : 0 ≤ y := le_min hx hC
  have hy1 : 0 ≤ 1-Real.exp (-y) := by simpa using neg_nonpos.mpr hy0
  have h1 : Real.exp y ≤ Real.exp C := Real.exp_le_exp.mpr (min_le_right _ _)
  have h2 : 1-Real.exp (-y) ≤ 1-Real.exp (-x) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (min_le_left _ _))) _
  have he : Real.exp y * (1-Real.exp (-y)) = Real.exp y-1 := by
    rw [mul_sub,mul_one,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  change Real.exp y ≤ _
  have ht := mul_le_mul h1 h2 hy1 (Real.exp_pos C).le
  linarith

theorem solution
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : Omega → ℝ) (hY : Measurable Y) (C : ℝ) (hC : 0 ≤ C)
    (Z H : ℕ → Omega → ℝ) (hZ : ∀ n, Measurable (Z n)) (hH : ∀ n, Measurable (H n))
    (hZ0 : ∀ n w, 0 ≤ Z n w)
    (heq : ∀ᵐ w ∂P, ∀ᶠ n in atTop, H n w = Y w)
    (hLapPos : 0 < ∫ w, Real.exp (-Y w) ∂P)
    (hLap : ∀ n, (∫ w, Real.exp (-Z n w) ∂P)^(n+1) = ∫ w, Real.exp (-Y w) ∂P)
    (hExp : ∀ n, Integrable (fun w => Real.exp (H n w)) P ∧
      (∫ w, Real.exp (H n w) ∂P) = (∫ w, Real.exp (min (Z n w) C) ∂P)^(n+1)) :
    Integrable (fun w => Real.exp (Y w)) P := by
  let q := ∫ w, Real.exp (-Y w) ∂P
  let M := Real.exp (-Real.exp C * Real.log q)
  have hBound (n : ℕ) : (∫ w, Real.exp (H n w) ∂P) ≤ M := by
    let a := ∫ w, Real.exp (-Z n w) ∂P
    let b := ∫ w, Real.exp (min (Z n w) C) ∂P
    have hA0 : 0 ≤ a := integral_nonneg fun _ => (Real.exp_pos _).le
    have hB0 : 0 ≤ b := integral_nonneg fun _ => (Real.exp_pos _).le
    have hAP : 0 < a := by
      by_contra! h
      have h0 : a = 0 := le_antisymm h hA0
      have hp : a^(n+1) = q := hLap n
      rw [h0,zero_pow (Nat.succ_ne_zero _)] at hp
      exact hLapPos.ne' hp.symm
    have hAi : Integrable (fun w => Real.exp (-Z n w)) P := by
      apply (integrable_const (1:ℝ)).mono' (Real.continuous_exp.measurable.comp (hZ n).neg).aestronglyMeasurable
      exact Eventually.of_forall fun w => by
        change ‖Real.exp (-Z n w)‖ ≤ 1
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        simpa using neg_nonpos.mpr (hZ0 n w)
    have hBi : Integrable (fun w => Real.exp (min (Z n w) C)) P := by
      apply (integrable_const (Real.exp C)).mono'
        (Real.continuous_exp.measurable.comp ((hZ n).min measurable_const)).aestronglyMeasurable
      exact Eventually.of_forall fun w => by
        change ‖Real.exp (min (Z n w) C)‖ ≤ Real.exp C
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (min_le_right _ _)
    have hBig : b ≤ 1 + Real.exp C*(1-a) := by
      have hIc : Integrable (fun _ : Omega => (1:ℝ)) P := integrable_const _
      have hIde : Integrable (fun w => 1-Real.exp (-Z n w)) P := hIc.sub hAi
      have h := integral_mono hBi (hIc.add (hIde.const_mul (Real.exp C)))
        (fun w => exponentOfCappedValueDominatedByLaplaceDeficitV1 (Z n w) C (hZ0 n w) hC)
      have hI1 : (∫ w, 1+Real.exp C*(1-Real.exp (-Z n w)) ∂P) =
          (∫ _ : Omega, (1:ℝ) ∂P) + ∫ w, Real.exp C*(1-Real.exp (-Z n w)) ∂P :=
        integral_add hIc (hIde.const_mul (Real.exp C))
      have hI2 : (∫ w, 1-Real.exp (-Z n w) ∂P) = (∫ _ : Omega, (1:ℝ) ∂P)-a :=
        integral_sub hIc hAi
      simp only [Pi.add_apply] at h
      rw [hI1,integral_const_mul,hI2,integral_const] at h
      simpa only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] using h
    have hLog : ((n+1:ℕ):ℝ)*(1-a) ≤ -Real.log q := by
      have he : Real.log q = ((n+1:ℕ):ℝ)*Real.log a := by
        change Real.log (∫ w, Real.exp (-Y w) ∂P) = _
        rw [← hLap n,Real.log_pow]
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hAP) (Nat.cast_nonneg (n+1))
      rw [he]
      linarith
    rw [(hExp n).2]
    change b^(n+1) ≤ _
    calc
      _ ≤ (Real.exp (Real.exp C*(1-a)))^(n+1) :=
        pow_le_pow_left₀ hB0 (hBig.trans (by simpa [add_comm] using Real.add_one_le_exp (Real.exp C*(1-a)))) _
      _ = Real.exp (Real.exp C*(((n+1:ℕ):ℝ)*(1-a))) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      _ ≤ M := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_left hLog (Real.exp_pos C).le
        linarith
  let F (n : ℕ) (w : Omega) := ENNReal.ofReal (Real.exp (H n w))
  have hFm (n : ℕ) : Measurable (F n) := (Real.continuous_exp.measurable.comp (hH n)).ennreal_ofReal
  have hAE : (fun w => liminf (fun n => F n w) atTop) =ᵐ[P] (fun w => ENNReal.ofReal (Real.exp (Y w))) := by
    filter_upwards [heq] with w hw
    apply Tendsto.liminf_eq
    exact tendsto_const_nhds.congr' (hw.mono fun n hn => by simp [F,hn])
  refine ⟨(Real.continuous_exp.measurable.comp hY).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w => (Real.exp_pos (Y w)).le)]
  calc
    _ = ∫⁻ w, liminf (fun n => F n w) atTop ∂P := lintegral_congr_ae hAE.symm
    _ ≤ liminf (fun n => ∫⁻ w, F n w ∂P) atTop := lintegral_liminf_le hFm
    _ ≤ ENNReal.ofReal M := by
      apply liminf_le_of_le (by isBoundedDefault)
      intro c hc
      have hTop : ∀ᶠ n in atTop, (∫⁻ w, F n w ∂P) ≤ ENNReal.ofReal M := by
        apply Eventually.of_forall
        intro n
        change (∫⁻ w, ENNReal.ofReal (Real.exp (H n w)) ∂P) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hExp n).1 (Eventually.of_forall fun w => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hBound n)
      obtain ⟨_,h1,h2⟩ := (hc.and hTop).exists
      exact h1.trans h2
    _ < ⊤ := ENNReal.ofReal_lt_top
