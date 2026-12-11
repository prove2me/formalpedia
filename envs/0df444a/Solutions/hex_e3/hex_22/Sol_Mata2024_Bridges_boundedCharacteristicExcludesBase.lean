-- Prove2me | solution 1 for Mata2024.Bridges.boundedCharacteristicExcludesBase
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:16:37.470464+00:00
-- url     : https://prove2.me/submissions/502686b0-6212-4f97-86f0-ab7d423183f8

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_df.hex_ae.Thm_Mata2024_Bridges_uniformCharacteristicBoundAtGenerator
import Theorems.hex_74.hex_be.Thm_Mata2024_Bridges_finiteMassFromCosineExponent
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (B : ℝ) (hB : 0≤B)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), ‖charFun (P.map (M.X t)) ξ-1‖ ≤ B*(t:ℝ)) :
    BV M ∧ adjustedDrift M=0 ∧ M.ν univ≠⊤ := by
  let N : Noba2021.Model P F := ⟨M.X,M.γ,M.σ2,M.ν,M.levy,M.adapted,M.triplet,M.natural,M.rightContinuous⟩
  let ν := M.ν
  letI : SigmaFinite ν := Noba2021.Bridges.levyMeasureSigmaFinite ν ⟨M.triplet.1,M.triplet.2.1⟩
  obtain ⟨Ψ,hψ,hre,him⟩ := Noba2021.Bridges.temporalCharacteristicComponents N
  have H (ξ : ℝ) : ‖Ψ ξ‖ ≤ B := by
    apply Mata2024.Bridges.uniformCharacteristicBoundAtGenerator
    intro t
    rw [← hψ t ξ]
    exact hChar t ξ
  have hRe (ξ : ℝ) : (M.σ2:ℝ)*ξ^2/2 + ∫ z,(1-Real.cos (ξ*z)) ∂ν ≤ B := by
    rw [← (hre ξ).2]
    exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (H ξ))
  have hNon (ξ : ℝ) : 0≤∫ z,(1-Real.cos (ξ*z)) ∂ν :=
    integral_nonneg (fun _ => sub_nonneg.mpr (Real.cos_le_one _))
  have hb (ξ : ℝ) : (∫⁻ z,ENNReal.ofReal (1-Real.cos (ξ*z)) ∂ν) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hre ξ).1
      (ae_of_all _ (fun _=> sub_nonneg.mpr (Real.cos_le_one _)))]
    exact ENNReal.ofReal_le_ofReal (by linarith [hRe ξ,mul_nonneg M.σ2.coe_nonneg (sq_nonneg ξ)])
  have hν := Mata2024.Bridges.finiteMassFromCosineExponent ν M.triplet.1 B hb
  have hνT : ν univ≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν
  letI : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hνT⟩
  have hσ : M.σ2=0 := by
    by_contra hn
    have hs : 0 < (M.σ2:ℝ) := by exact_mod_cast pos_of_ne_zero hn
    let x := 1+2*B/(M.σ2:ℝ)
    have hx : 1≤x := le_add_of_nonneg_right (div_nonneg (by positivity) hs.le)
    have H₀ : (M.σ2:ℝ)*x = (M.σ2:ℝ)+2*B := by
      unfold x
      field_simp [hs.ne']
    have H₁ : (M.σ2:ℝ)*x ≤ (M.σ2:ℝ)*x^2 := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      nlinarith [mul_nonneg (show 0≤x from zero_le_one.trans hx) (sub_nonneg.mpr hx)]
    linarith [hRe x,hNon x]
  have hSmall : (∫⁻ z in {z : ℝ | |z|<1},ENNReal.ofReal |z| ∂ν) < ⊤ := by
    have h : (∫⁻ z in {z : ℝ | |z|<1},ENNReal.ofReal |z| ∂ν) ≤
          ∫⁻ _ in {z : ℝ | |z|<1},(1:ℝ≥0∞) ∂ν :=
      lintegral_mono_ae ((ae_restrict_mem (measurableSet_lt continuous_abs.measurable measurable_const)).mono
        (fun z hz => by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (le_of_lt hz)))
    exact h.trans_lt (by simp [lintegral_const])
  let D : Set ℝ := {z | |z|<1}
  have hmD : MeasurableSet D := measurableSet_lt continuous_abs.measurable measurable_const
  have hD : Integrable (D.indicator id) ν := Integrable.of_bound
    (measurable_id.indicator hmD).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      by_cases hz : z∈D
      · rw [indicator_of_mem hz, id_eq,Real.norm_eq_abs]
        exact le_of_lt hz
      · simp [indicator_of_notMem hz])
  have hsI (ξ : ℝ) : Integrable (fun z => Real.sin (ξ*z)) ν :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun _ => Real.abs_sin_le_one _))
  have him' (ξ : ℝ) : (Ψ ξ).im =
      adjustedDrift M*ξ + ∫ z,Real.sin (ξ*z) ∂ν := by
    have he (z : ℝ) : (if |z|<1 then ξ*z else 0)=ξ*D.indicator id z := by
      by_cases hz : z∈D
      · rw [indicator_of_mem hz,if_pos (show |z|<1 from hz),id_eq]
      · rw [indicator_of_notMem hz,if_neg (show ¬|z|<1 from hz),mul_zero]
    have K := him ξ
    simp_rw [he] at K
    rw [integral_sub (hsI ξ) (hD.const_mul ξ),integral_const_mul,integral_indicator hmD] at K
    change (Ψ ξ).im=(M.γ-(∫ z in D,z ∂ν))*ξ+∫ z,Real.sin (ξ*z) ∂ν
    rw [K]
    change M.γ*ξ+((∫ z, Real.sin (ξ*z) ∂ν)-ξ*(∫ z in D,z ∂ν)) = _
    ring
  have hAbs (ξ : ℝ) : |∫ z,Real.sin (ξ*z) ∂ν| ≤ ν.real univ := by
    refine abs_integral_le_integral_abs.trans ?_
    have H := integral_mono (hsI ξ).abs (integrable_const (1:ℝ)) (fun z => Real.abs_sin_le_one (ξ*z))
    simpa only [integral_const,smul_eq_mul,mul_one] using H
  have hDrift : adjustedDrift M=0 := by
    by_contra hn
    have hA := abs_pos.mpr hn
    let x := (B+ν.real univ+1)/|adjustedDrift M|
    have hx : 0≤x := div_nonneg (by positivity) hA.le
    have he : |adjustedDrift M*x|=B+ν.real univ+1 := by
      rw [abs_mul,abs_of_nonneg hx]
      unfold x
      field_simp [hA.ne']
    have hv : |adjustedDrift M*x| ≤ B+ν.real univ := by
      rw [show adjustedDrift M*x=(Ψ x).im-(∫ z,Real.sin (x*z) ∂ν) by linarith [him' x]]
      exact (abs_sub _ _).trans (add_le_add ((Complex.abs_im_le_norm _).trans (H x)) (hAbs x))
    rw [he] at hv
    linarith
  exact ⟨⟨hσ,hSmall⟩,hDrift,hνT⟩
