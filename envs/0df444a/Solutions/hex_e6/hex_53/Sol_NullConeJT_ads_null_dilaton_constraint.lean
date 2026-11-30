-- Prove2me | solution 1 for NullConeJT.ads_null_dilaton_constraint
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:46:03.671554+00:00
-- url     : https://prove2.me/submissions/89325dc4-9076-40d0-895b-d070ca4a2e61

import Theorems.hex_52.hex_08.Thm_NullConeJT_ads_null_stationarity_equations
import Definitions.hex_24.hex_b0.Def_NullConeJTDilatonVariation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter Set NullConeJT
open scoped ContDiff Topology

private theorem scaleDerivative (L : ℝ) (p : Point) (cosine : Real.cos p.2 ≠ 0) :
    HasFDerivAt (adsScale L) ((adsScale L p * Real.tan p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have d := (hasDerivAt_const p.2 L).div (Real.hasDerivAt_cos p.2) cosine
  have coefficient : (0 * Real.cos p.2 - L * (-Real.sin p.2)) / Real.cos p.2 ^ 2 =
      adsScale L p * Real.tan p.2 := by
    simp [adsScale, Real.tan_eq_sin_div_cos]
    field_simp [cosine]
  have h : HasDerivAt (fun s => L / Real.cos s) (adsScale L p * Real.tan p.2) p.2 :=
    d.congr_deriv coefficient
  exact h.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt

theorem solution (D : Set Point) (L : ℝ) (spin : OneForm) (m : Fin 3 → Point → ℝ)
    (φ : Point → ℝ) (boundary : ℝ) (stationary : JTAdsNullStationary D L spin m φ boundary) :
    ∀ p ∈ closure D, |p.2| < Real.pi / 2 →
      rightDerivative (rightDerivative (m 2)) p - 2 * Real.tan p.2 * rightDerivative (m 2) p =
        -((rightDerivative φ p) ^ 2) := by
  have equations := NullConeJT.ads_null_stationarity_equations D L spin m φ boundary stationary
  let Y := nullAuxiliary m
  let A := adsScale L
  let dΦ := rightDerivative (m 2)
  have regDΦ : ContDiff ℝ 1 dΦ :=
    (stationary.dilatonRegular.fderiv_right (by norm_num)).clm_apply contDiff_const
  have spinEquation : EqOn (fun p => A p * Y p) (fun p => -dΦ p) D := by
    intro p hp
    change A p * Y p = -dΦ p
    linarith [(equations p hp).1]
  have onD (p : Point) (hp : p ∈ D) :
      rightDerivative dΦ p - 2 * Real.tan p.2 * dΦ p = -((rightDerivative φ p) ^ 2) := by
    have hc := (Real.cos_pos_of_mem_Ioo (abs_lt.mp (stationary.strip p hp))).ne'
    have hA := scaleDerivative L p hc
    have hY := stationary.auxiliaryRegular.differentiable one_ne_zero p
    have hDΦ := regDΦ.differentiable one_ne_zero p
    have areaDerivative : rightDerivative A p = A p * Real.tan p.2 := by
      change fderiv ℝ (adsScale L) p (1, 1) = _
      rw [hA.fderiv]
      simp [A]
    have hProd : rightDerivative (fun q => A q * Y q) p =
        A p * rightDerivative Y p + Y p * rightDerivative A p := by
      change fderiv ℝ (A * Y) p (1, 1) = _
      rw [fderiv_mul hA.differentiableAt hY]
      simp [rightDerivative, smul_eq_mul, A, Y]
    have negDeriv : rightDerivative (fun q => -dΦ q) p = -rightDerivative dΦ p := by
      have h : HasFDerivAt (fun q => -dΦ q) (-(fderiv ℝ dΦ p)) p := hDΦ.hasFDerivAt.neg
      unfold rightDerivative
      rw [h.fderiv]
      rfl
    have derivativeEq : rightDerivative (fun q => A q * Y q) p =
        rightDerivative (fun q => -dΦ q) p := by
      unfold rightDerivative
      rw [(spinEquation.eventuallyEq_of_mem (stationary.openD.mem_nhds hp)).fderiv_eq (𝕜 := ℝ)]
    rw [hProd, areaDerivative, negDeriv] at derivativeEq
    have hScale : A p ≠ 0 := div_ne_zero stationary.radius.ne' hc
    have spinAt : dΦ p + A p * Y p = 0 := (equations p hp).1
    have shearAt : rightDerivative Y p - Real.tan p.2 * Y p =
        (rightDerivative φ p) ^ 2 / A p := (equations p hp).2
    have weighted : A p * (rightDerivative Y p - Real.tan p.2 * Y p) =
        (rightDerivative φ p) ^ 2 := by
      rw [shearAt]
      field_simp [hScale]
    linear_combination derivativeEq - weighted - (2 * Real.tan p.2) * spinAt
  let residual := fun p : Point => Real.cos p.2 * (rightDerivative dΦ p + (rightDerivative φ p) ^ 2) -
    2 * Real.sin p.2 * dΦ p
  have secondContinuous : Continuous (rightDerivative dΦ) :=
    (regDΦ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have fluxContinuous : Continuous (rightDerivative φ) :=
    (stationary.matterRegular.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have residualContinuous : Continuous residual :=
    ((Real.continuous_cos.comp continuous_snd).mul (secondContinuous.add (fluxContinuous.pow 2))).sub
      ((continuous_const.mul (Real.continuous_sin.comp continuous_snd)).mul regDΦ.continuous)
  have inDomain : EqOn residual (fun _ => 0) D := by
    intro p hp
    have hc := (Real.cos_pos_of_mem_Ioo (abs_lt.mp (stationary.strip p hp))).ne'
    have h := onD p hp
    rw [Real.tan_eq_sin_div_cos] at h
    field_simp [hc] at h
    dsimp [residual]
    linear_combination h
  intro p hp hstrip
  have hc := (Real.cos_pos_of_mem_Ioo (abs_lt.mp hstrip)).ne'
  have h := inDomain.closure residualContinuous continuous_const hp
  change Real.cos p.2 * (rightDerivative dΦ p + (rightDerivative φ p) ^ 2) -
    2 * Real.sin p.2 * dΦ p = 0 at h
  change rightDerivative dΦ p - 2 * Real.tan p.2 * dΦ p = -((rightDerivative φ p) ^ 2)
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]
  linear_combination h
