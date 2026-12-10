-- Prove2me | solution 1 for Mata2024.Bridges.levySmallTimeMixedMomentFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:04:25.91048+00:00
-- url     : https://prove2.me/submissions/5e0c7254-516e-4529-8b38-c3b2460f58d4

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_0d.hex_eb.Thm_Noba2021_Bridges_unitMomentImpliesLargeJumpMoment
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_6b.hex_bb.Thm_Noba2021_Bridges_cosineMixedKernelLower
import Theorems.hex_3c.hex_ef.Thm_Noba2021_Bridges_cosineLevyQuantitativeUpper
import Theorems.hex_62.hex_2a.Thm_Noba2021_Bridges_cosineCharacteristicKernel
import Theorems.hex_ba.hex_e8.Thm_Noba2021_Bridges_characteristicRealExponentBounds
import Theorems.hex_61.hex_1d.Thm_Noba2021_Bridges_compensatedSineIntegralBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ t : ℝ≥0, t ≤ 1 →
      (∫⁻ ω, ENNReal.ofReal (min ((M.X t ω)^2) |M.X t ω|) ∂P) ≤ (t:ℝ≥0∞)*C := by
  have hn : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  letI : SigmaFinite M.ν := Noba2021.Bridges.levyMeasureSigmaFinite M.ν hn
  have hb := Noba2021.Bridges.unitMomentImpliesLargeJumpMoment P F M hM
  have hbig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1 ≤ |z|} M.ν :=
    ⟨measurable_abs.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall abs_nonneg)).mpr hb⟩
  obtain ⟨D,hD,hDb⟩ := Noba2021.Bridges.compensatedSineIntegralBound M.ν hn hbig
  obtain ⟨Ψ,hψ,hre,him⟩ := Noba2021.Bridges.temporalCharacteristicComponents M
  obtain ⟨c,hc,hcl⟩ := Noba2021.Bridges.cosineMixedKernelLower
  let B := |M.γ|+D
  let K := (M.σ2:ℝ)/2+B^2/2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let J := ENNReal.ofReal (5/2)*(∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) +
       (∫⁻ z, ENNReal.ofReal (min 1 (z^2)) ∂M.ν)
  let C := (ENNReal.ofReal K+J) / ENNReal.ofReal c
  have hJ : J < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb,hn.2⟩
  refine ⟨C,ENNReal.div_lt_top (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hJ⟩).ne
    (ENNReal.ofReal_pos.mpr hc).ne',?_⟩
  intro t ht
  let μ := P.map (M.X t)
  have htMeas : Measurable (M.X t) := (M.adapted t).mono (F.le t) le_rfl
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map htMeas.aemeasurable
  let f (ξ z : ℝ) := ENNReal.ofReal ((1-Real.cos (ξ*z))/ξ^2)
  have hf : Measurable (Function.uncurry f) := by unfold Function.uncurry f; fun_prop
  have hbin (ξ : ℝ) (hξ : ξ ∈ Ioc (0:ℝ) 1) :
      (∫⁻ z, f ξ z ∂μ) ≤ (t:ℝ≥0∞) * (ENNReal.ofReal K + ∫⁻ z, f ξ z ∂M.ν) := by
    let ψ := (↑(t:ℝ):ℂ)*Ψ ξ
    have hneg : -(Ψ ξ).re ≥ 0 := by
      rw [(hre ξ).2]
      exact add_nonneg (by positivity) (integral_nonneg (fun z => sub_nonneg.mpr (Real.cos_le_one _)))
    have hr : -ψ.re = (t:ℝ) * (-(Ψ ξ).re) := by
      simp only [ψ,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      ring
    have hn' : 0 ≤ -ψ.re := hr ▸ mul_nonneg t.coe_nonneg hneg
    have hd := (Noba2021.Bridges.characteristicRealExponentBounds ψ (-ψ.re)
      (by linarith) (by linarith)).2.2
    have hib : |(Ψ ξ).im| ≤ B*ξ := by
      rw [him ξ]
      have h := hDb ξ (by rw [abs_of_pos hξ.1]; exact hξ.2)
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_of_pos hξ.1] at *
      dsimp [B]
      linarith
    have hs : (Ψ ξ).im^2 ≤ B^2*ξ^2 := by
      rw [← sq_abs ((Ψ ξ).im),← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hib _
    have hi : ψ.im^2 ≤ (t:ℝ)*(B^2*ξ^2) := by
      simp only [ψ,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,mul_pow]
      have ht' : (t:ℝ) ≤ 1 := by exact_mod_cast ht
      have hts : (t:ℝ)^2 ≤ (t:ℝ) := by nlinarith [mul_nonneg t.coe_nonneg (sub_nonneg.mpr ht')]
      calc
        _ ≤ (t:ℝ)^2 * (B^2*ξ^2) := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_right hts (by positivity)
    have hI : Integrable (fun z : ℝ => (1-Real.cos (ξ*z))/ξ^2) M.ν := (hre ξ).1.div_const _
    change (∫⁻ z, ENNReal.ofReal ((1-Real.cos (ξ*z))/ξ^2) ∂μ) ≤ _
    rw [Noba2021.Bridges.cosineCharacteristicKernel μ ξ]
    change ENNReal.ofReal ((1-(charFun (P.map (M.X t)) ξ).re)/ξ^2) ≤ _
    rw [hψ,show (↑(t:ℝ):ℂ)*Ψ ξ = ψ from rfl]
    have hi' : (∫⁻ z, f ξ z ∂M.ν) = ENNReal.ofReal ((∫ z, (1-Real.cos (ξ*z)) ∂M.ν)/ξ^2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun z =>
        div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _))),integral_div]
    rw [hi',← ENNReal.ofReal_add hK (div_nonneg (integral_nonneg (fun z =>
      sub_nonneg.mpr (Real.cos_le_one _))) (sq_nonneg _)),
      ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul t.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have hs' : 0 < ξ^2 := sq_pos_of_pos hξ.1
    rw [div_le_iff₀ hs']
    have hh : ((t:ℝ)*(K+(∫ z, (1-Real.cos (ξ*z)) ∂M.ν)/ξ^2))*ξ^2 =
        (t:ℝ)*(K*ξ^2+(∫ z, (1-Real.cos (ξ*z)) ∂M.ν)) := by
      rw [mul_assoc,add_mul,div_mul_cancel₀ _ hs'.ne']
    rw [hh]
    have hd' := hd
    rw [hr,(hre ξ).2] at hd'
    dsimp [K]
    linarith
  let G (z : ℝ) := ENNReal.ofReal (min (z^2) |z|)
  have hG : Measurable G := by unfold G; fun_prop
  have hbound : ENNReal.ofReal c * (∫⁻ z, G z ∂μ) ≤ (t:ℝ≥0∞)*(ENNReal.ofReal K+J) := by
    calc
      _ ≤ ∫⁻ ξ in Ioc (0:ℝ) 1, ∫⁻ z, f ξ z ∂μ := by
        rw [← lintegral_const_mul _ hG,lintegral_lintegral_swap (μ:= volume.restrict (Ioc 0 1)) (ν:=μ) hf.aemeasurable]
        apply lintegral_mono
        intro z
        change ENNReal.ofReal c * ENNReal.ofReal (min (z^2) |z|) ≤ _
        rw [← ENNReal.ofReal_mul hc.le]
        exact hcl z
      _ ≤ ∫⁻ ξ in Ioc (0:ℝ) 1, (t:ℝ≥0∞)*(ENNReal.ofReal K+∫⁻ z, f ξ z ∂M.ν) :=
        setLIntegral_mono' measurableSet_Ioc hbin
      _ = (t:ℝ≥0∞)*(ENNReal.ofReal K + ∫⁻ ξ in Ioc (0:ℝ) 1, ∫⁻ z, f ξ z ∂M.ν) := by
        rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,lintegral_add_left measurable_const,
          lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
        simp
      _ ≤ _ := by gcongr; exact Noba2021.Bridges.cosineLevyQuantitativeUpper M.ν hn
  have hD' : (∫⁻ z, G z ∂μ) ≤ (t:ℝ≥0∞)*C := by
    have hh : (∫⁻ z, G z ∂μ) * ENNReal.ofReal c ≤ (t:ℝ≥0∞)*(ENNReal.ofReal K+J) := by
      rw [mul_comm (∫⁻ z, G z ∂μ)]; exact hbound
    have H := (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 hh
    show _ ≤ (t:ℝ≥0∞)*((ENNReal.ofReal K+J)/ENNReal.ofReal c)
    simpa only [div_eq_mul_inv,mul_assoc] using H
  change (∫⁻ ω, G (M.X t ω) ∂P) ≤ _
  rw [← lintegral_map hG htMeas]
  exact hD'
