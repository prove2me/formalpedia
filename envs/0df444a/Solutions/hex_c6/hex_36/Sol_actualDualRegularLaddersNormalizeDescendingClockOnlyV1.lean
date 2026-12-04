-- Prove2me | solution 1 for actualDualRegularLaddersNormalizeDescendingClockOnlyV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:03:00.992809+00:00
-- url     : https://prove2.me/submissions/7231bff3-908f-44c2-8a86-15367474c1c3

import Theorems.hex_8a.hex_f0.Thm_regularAdmissibleMaximumClockPositiveRescaleV1
import Theorems.hex_30.hex_c7.Thm_unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem unitTimeRealLawOfActualLadderComplexLawV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (κ : ℂ → ℂ → ℂ)
    (hκ : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime L r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*κ a b)) :
    ∀ r : NNReal, (∫ w, let t := inverseLocalTime L r w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) =
      Real.exp (-(r:ℝ)*(κ 1 0).re) := by
  classical
  intro r
  let f (w : Ω) : ℝ := let t := inverseLocalTime L r w
    if t = ⊤ then 0 else Real.exp (-((t.untopD 0 : NNReal):ℝ))
  have hF : (∫ w, (f w : ℂ) ∂P) = Complex.exp (-(↑(r : ℝ) : ℂ)*κ 1 0) := by
    rw [← hκ 1 0 (by simp) (by simp) r]
    apply integral_congr_ae
    filter_upwards [] with w
    dsimp only [f]
    split_ifs
    · simp
    · rw [Complex.ofReal_exp]
      simp
  rw [integral_complex_ofReal] at hF
  have hNorm := congrArg (fun z : ℂ => ‖z‖) hF
  have hf : 0 ≤ ∫ w, f w ∂P := integral_nonneg (fun w => by
    dsimp only [f]; split_ifs
    · exact le_rfl
    · exact (Real.exp_pos _).le)
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hf,Complex.norm_exp,
    Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,
    Complex.ofReal_im,neg_zero,zero_mul,sub_zero] using hNorm

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (Lup Ldown : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X) (hNC : ¬ IsCompoundPoissonProcess P X)
    (hLU : IsAdmissibleLocalTimeAtMaximum P F X Lup)
    (hLD : IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) Ldown)
    (hRegD : IsRegularFor P (fun s w => -X s w) 0 (Ici 0))
    (Ψ : ℝ → ℂ) (ku kd : ℂ → ℂ → ℂ)
    (hΨ : ∀ (t : NNReal) (theta : ℝ),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : ℂ)) ∂P) =
        Complex.exp (-(↑(t : ℝ) : ℂ) * Ψ theta))
    (hKU : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Lup r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum X (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*ku a b))
    (hKD : ∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
      (∫ w, let t := inverseLocalTime Ldown r w
        if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
          (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
          b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*kd a b))
    (hHolU : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (ku a) {b : ℂ | 0 < b.re})
    (hHolD : ∀ a : ℂ, 0 < a.re → DifferentiableOn ℂ (kd a) {b : ℂ | 0 < b.re})
    (hConU : ContinuousOn (fun ab : ℂ × ℂ => ku ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hConD : ContinuousOn (fun ab : ℂ × ℂ => kd ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re})
    (hPosU : 0 < (ku 1 0).re) (hPosD : 0 < (kd 1 0).re) :
    ∃ (c : NNReal), 0 < c ∧
      let L' := fun t w => c * Ldown t w
      let k' := fun a b => kd a b / ((c:ℝ):ℂ)
      IsAdmissibleLocalTimeAtMaximum P F (fun s w => -X s w) L' ∧
      (∀ (a b : ℂ), 0 ≤ a.re → 0 ≤ b.re → ∀ r : NNReal,
        (∫ w, let t := inverseLocalTime L' r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum (fun s w => -X s w) (t.untopD 0) w) : ℂ))) ∂P) =
          Complex.exp (-(↑(r : ℝ) : ℂ)*k' a b)) ∧
      (∀ θ : ℝ, ku 0 (-Complex.I*(θ:ℂ)) * k' 0 (Complex.I*(θ:ℂ)) = Ψ θ) := by
  classical
  let c := Real.toNNReal ((ku 1 0).re * (kd 1 0).re)
  have hcR : (c:ℝ) = (ku 1 0).re * (kd 1 0).re :=
    Real.coe_toNNReal _ (mul_nonneg hPosU.le hPosD.le)
  have hcR0 : 0 < (c:ℝ) := hcR.symm ▸ mul_pos hPosU hPosD
  have hc : 0 < c := by exact_mod_cast hcR0
  have hcC : ((c:ℝ):ℂ) ≠ 0 := by exact_mod_cast hcR0.ne'
  let N := fun t w => -X t w
  let L' := fun t w => c * Ldown t w
  let k' := fun a b => kd a b / ((c:ℝ):ℂ)
  obtain ⟨hL',hInv⟩ := regularAdmissibleMaximumClockPositiveRescaleV1 P F N Ldown hRegD hLD c hc
  have hK' (a b : ℂ) (ha : 0 ≤ a.re) (hb : 0 ≤ b.re) (r : NNReal) :
      (∫ w, let t := inverseLocalTime L' r w
          if t = ⊤ then (0:ℂ) else Complex.exp (-(a *
            (↑((t.untopD 0 : NNReal) : ℝ) : ℂ) +
            b * (↑(runningMaximum N (t.untopD 0) w) : ℂ))) ∂P) =
        Complex.exp (-(↑(r : ℝ) : ℂ)*k' a b) := by
    simp_rw [show ∀ w, inverseLocalTime L' r w = inverseLocalTime Ldown (r/c) w from hInv r]
    rw [hKD a b ha hb (r/c)]
    congr 1
    dsimp only [k']
    push_cast
    field_simp
  have hHol' (a : ℂ) (ha : 0 < a.re) : DifferentiableOn ℂ (k' a) {b : ℂ | 0 < b.re} :=
    (hHolD a ha).div_const _
  have hCon' : ContinuousOn (fun ab : ℂ × ℂ => k' ab.1 ab.2) {ab | 0 ≤ ab.1.re ∧ 0 ≤ ab.2.re} :=
    hConD.div_const _
  have hScale : Real.log (∫ w, let t := inverseLocalTime Lup 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) *
    Real.log (∫ w, let t := inverseLocalTime L' 1 w
      if t = ⊤ then (0:ℝ) else Real.exp (-((t.untopD 0 : NNReal):ℝ)) ∂P) = 1 := by
    simp_rw [show ∀ w, inverseLocalTime L' 1 w = inverseLocalTime Ldown (1/c) w from hInv 1]
    rw [unitTimeRealLawOfActualLadderComplexLawV1 P X Lup ku hKU 1,
      unitTimeRealLawOfActualLadderComplexLawV1 P N Ldown kd hKD (1/c),
      Real.log_exp,Real.log_exp]
    push_cast
    rw [hcR]
    field_simp [hPosU.ne',hPosD.ne']
    <;> ring
  refine ⟨c,hc,hL',hK',?_⟩
  exact unitTimeLadderNormalisationDeterminesCharacteristicBoundaryV1 P F X Lup L'
    hX hNC hLU hL' Ψ ku k' hΨ hKU hK' hHolU hHol' hConU hCon' hScale
