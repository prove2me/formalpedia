-- Prove2me | solution 1 for triangularRenewalSmoothingProvidesBoundedTailAndHarmonicProfilesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:20:01.703545+00:00
-- url     : https://prove2.me/submissions/3ea88fe1-7895-493a-abce-dfc513219ee6

import Mathlib
import Theorems.hex_73.hex_b4.Thm_Kyprianou_Ch05_renewalLaplaceGeometric
import Theorems.hex_d6.hex_55.Thm_Kyprianou_Ch05_measureEqOfFinitePositiveLaplace
import Theorems.hex_bb.hex_a0.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_withdensity_to_iterated_public
import Theorems.hex_16.hex_38.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_tonelli_swap_public
import Theorems.hex_42.hex_6b.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_inner_exp_lintegral_public
import Theorems.hex_4d.hex_e8.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_laplace_tsub_public
import Theorems.hex_5a.hex_a4.Thm_AvramDividend_Classical_positive_laplace_functional_convolution
import Theorems.hex_dc.hex_86.Thm_AvramDividend_Classical_positiveLIntegral_exp_neg_mul_Ioi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Set Filter Kyprianou.Ch05 Kyprianou.Ch08.StageB
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (A : Measure ℝ) [IsProbabilityMeasure A] (hSupport : A (Iio 0) = 0)
    (hMean : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤) (l : ℝ) (hl : 0 < l) :
    ∃ (Z : ℝ → ℝ) (c C : ℝ) (K : ENNReal), 0 < c ∧ 0 < C ∧
      (∀ x : ℝ, Z x = c * ∫ z, max 0 (l+1 - |x-z|) ∂(Kyprianou.Ch05.renewalMeasure A)) ∧
      UniformContinuous Z ∧ (∀ x, 0 ≤ Z x ∧ Z x ≤ 1) ∧
      (∀ x : ℝ, ((Kyprianou.Ch05.renewalMeasure A) (Ioc x (x+l))).toReal ≤ C * Z x) ∧
      (∀ᶠ x in atTop, Z x = ∫ y, Z (x-y) ∂A) ∧ K ≠ ⊤ ∧
      ∀ x, (∫⁻ s in Ici (0:ℝ), A (Ioi s) * ENNReal.ofReal (Z (x-s)) ∂volume) ≤ K := by
  have infinitePositiveRenewalMeanGivesStrictLaplaceGapV1
      (A : Measure ℝ) [IsProbabilityMeasure A] (hSupp : A (Iio 0) = 0)
      (hMean : (∫⁻ y, ENNReal.ofReal y ∂A) = ⊤) :
      (∀ h : ℝ, A (Ioi h) ≠ 0) ∧ ∀ θ : ℝ, 0 < θ →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂A) < 1 := by
    have hp (h : ℝ) : A (Ioi h) ≠ 0 := by
      intro hn
      have hae : ∀ᵐ y ∂A, y ≤ h := by
        apply ae_iff.mpr
        exact measure_mono_null (fun y hy => lt_of_not_ge hy) hn
      have hle : (∫⁻ y, ENNReal.ofReal y ∂A) ≤ ENNReal.ofReal h := by
        calc
          _ ≤ ∫⁻ _ : ℝ, ENNReal.ofReal h ∂A := lintegral_mono_ae (hae.mono fun _ hy => ENNReal.ofReal_le_ofReal hy)
          _ = _ := by simp
      rw [hMean] at hle
      exact ENNReal.ofReal_ne_top (top_unique hle)
    refine ⟨hp,?_⟩
    intro θ hθ
    let E (y : ℝ) := Real.exp (-θ*y)
    have hnn : ∀ᵐ y ∂A, 0 ≤ y := by
      apply ae_iff.mpr
      exact measure_mono_null (fun y hy => lt_of_not_ge hy) hSupp
    have hle : E ≤ᵐ[A] (fun _ => (1:ℝ)) :=
      hnn.mono fun y hy => Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ.le) hy)
    have hi : Integrable E A := (integrable_const (1:ℝ)).mono'
      ((measurable_const.mul measurable_id).exp.aestronglyMeasurable) (hle.mono fun y hy => by
        rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact hy)
    have hIE : (∫ y, E y ∂A) < 1 := by
      have hup := integral_mono_ae hi (integrable_const 1) hle
      simp only [integral_const,probReal_univ,one_smul] at hup
      apply lt_of_le_of_ne hup
      intro he
      have he' : (∫ y, E y ∂A) = ∫ _ : ℝ, (1:ℝ) ∂A := by simpa using he
      have hEq := (integral_eq_iff_of_ae_le hi (integrable_const 1) hle).mp he'
      apply hp 0
      apply measure_mono_null (t := {y | ¬ E y = (1:ℝ)}) _ (ae_iff.mp hEq)
      intro y hy
      exact ne_of_lt (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hθ) hy))
    change (∫⁻ y, ENNReal.ofReal (E y) ∂A) < 1
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun y => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_one.mpr hIE

  have renewalConvolvedWithIntegratedTailEqualsPositiveLebesgueV1
      (A : Measure ℝ) [IsProbabilityMeasure A] (hsupp : A (Iio 0) = 0)
      (hGap : ∀ θ : ℝ, 0 < θ →
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-θ*y)) ∂A) < 1) :
      (renewalMeasure A).conv (volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)) =
        volume.restrict (Ici (0:ℝ)) := by
    let H : Measure ℝ := volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)
    let E (θ y : ℝ) := ENNReal.ofReal (Real.exp (-θ*y))
    have hH (θ : ℝ) (hθ : 0 < θ) :
        (∫⁻ y, E θ y ∂H) = (1 - ∫⁻ z, E θ z ∂A) / ENNReal.ofReal θ := by
      have h₁ := p2m81_tail_kernel_withdensity_to_iterated_public 1 A θ
      simp only [ENNReal.ofReal_one,one_mul] at h₁
      change (∫⁻ y, E θ y ∂H) = _ at h₁
      rw [h₁,p2m81_tail_kernel_tonelli_swap_public θ A inferInstance]
      simp_rw [p2m81_tail_kernel_inner_exp_lintegral_public θ hθ]
      simp_rw [div_eq_mul_inv]
      rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hθ).ne'),p2m81_tail_kernel_laplace_tsub_public θ hθ A inferInstance hsupp]
    have hL (θ : ℝ) (hθ : 0 < θ) : (∫⁻ y, E θ y ∂volume.restrict (Ici (0:ℝ))) = (ENNReal.ofReal θ)⁻¹ := by
      rw [Measure.restrict_congr_set (Ioi_ae_eq_Ici).symm]
      simpa [E,ENNReal.ofReal_div_of_pos hθ,ENNReal.ofReal_inv_of_pos hθ,div_eq_mul_inv] using
        AvramDividend.Classical.positiveLIntegral_exp_neg_mul_Ioi θ 0 hθ
    have hConv (θ : ℝ) (hθ : 0 < θ) :
        (∫⁻ y, E θ y ∂((renewalMeasure A).conv H)) = (ENNReal.ofReal θ)⁻¹ := by
      change (∫⁻ z, ENNReal.ofReal (Real.exp (-θ*z)) ∂((renewalMeasure A).conv H)) = _
      rw [AvramDividend.Classical.positive_laplace_functional_convolution,renewalLaplaceGeometric]
      change _ * (∫⁻ y, E θ y ∂H) = _
      rw [hH θ hθ,div_eq_mul_inv,← mul_assoc]
      have hn : (1 - ∫⁻ y, E θ y ∂A) ≠ 0 := (tsub_pos_of_lt (hGap θ hθ)).ne'
      have hf : (1 - ∫⁻ y, E θ y ∂A) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      rw [ENNReal.inv_mul_cancel hn hf,one_mul]
    change (renewalMeasure A).conv H = _
    apply measureEqOfFinitePositiveLaplace
    · intro θ hθ
      rw [show (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂((renewalMeasure A).conv H)) = _ from hConv θ hθ]
      exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hθ).ne')
    · intro θ hθ
      exact (hConv θ hθ).trans (hL θ hθ).symm

  have positiveLaplaceGapGivesRenewalEquationV1
      (A : Measure ℝ) [IsProbabilityMeasure A]
      (hGap : ∀ θ : ℝ, 0 < θ →
        (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂A) < 1) :
      renewalMeasure A = Measure.dirac (0 : ℝ) + (renewalMeasure A).conv A := by
    apply measureEqOfFinitePositiveLaplace
    · intro θ hθ
      rw [renewalLaplaceGeometric]
      exact lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt (hGap θ hθ)).ne')
    · intro θ hθ
      let p := ∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂A
      have hp : p < 1 := hGap θ hθ
      rw [lintegral_add_measure,lintegral_dirac,AvramDividend.Classical.positive_laplace_functional_convolution,
        renewalLaplaceGeometric]
      simp only [mul_zero,Real.exp_zero,ENNReal.ofReal_one]
      change (1-p)⁻¹ = 1+(1-p)⁻¹*p
      have hn : (1-p) ≠ 0 := (tsub_pos_of_lt hp).ne'
      have hf : (1-p) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
      calc
        _ = ((1-p)+p)*(1-p)⁻¹ := by rw [tsub_add_cancel_of_le hp.le,one_mul]
        _ = _ := by rw [add_mul,ENNReal.mul_inv_cancel hn hf,mul_comm p _]

  have renewalTailConvolutionGivesUniformIntervalBoundV1
      (U H : Measure ℝ) [SFinite H]
      (hNorm : Measure.map (fun z : ℝ × ℝ => z.1 + z.2) (U.prod H) =
        volume.restrict (Ici (0:ℝ))) (x h : ℝ) (hh : 0 < h) :
      U (Ioc x (x+h)) * H (Icc 0 h) ≤ ENNReal.ofReal (2*h) := by
    let add (z : ℝ × ℝ) := z.1 + z.2
    have hAdd : Measurable add := measurable_fst.add measurable_snd
    calc
      U (Ioc x (x+h)) * H (Icc 0 h) = (U.prod H) ((Ioc x (x+h)) ×ˢ (Icc 0 h)) :=
        (Measure.prod_prod _ _).symm
      _ ≤ (U.prod H) (add ⁻¹' Ioc x (x+2*h)) := by
        apply measure_mono
        intro z hz
        change x < z.1+z.2 ∧ z.1+z.2 ≤ x+2*h
        rcases hz with ⟨⟨hx,hy⟩,⟨hz,hw⟩⟩
        exact ⟨by linarith,by linarith⟩
      _ = Measure.map add (U.prod H) (Ioc x (x+2*h)) :=
        (Measure.map_apply hAdd measurableSet_Ioc).symm
      _ = (volume.restrict (Ici (0:ℝ))) (Ioc x (x+2*h)) := by rw [show Measure.map add (U.prod H) = volume.restrict (Ici (0:ℝ)) from hNorm]
      _ ≤ volume (Ioc x (x+2*h)) := Measure.restrict_le_self _
      _ = ENNReal.ofReal (2*h) := by rw [Real.volume_Ioc,show x+2*h-x=2*h by ring]

  have normalizedRenewalBoundsAllTranslatedCompactWindowsV1
      (A U : Measure ℝ) [IsProbabilityMeasure A] (hUnbounded : ∀ r : ℝ, A (Ioi r) ≠ 0)
      (hRect : ∀ x h : ℝ, 0 < h → U (Ioc x (x+h)) *
        (volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)) (Icc 0 h)
        ≤ ENNReal.ofReal (2*h)) (R : ℝ) (hR : 0 < R) :
      ∃ B : ENNReal, B ≠ ⊤ ∧ ∀ x : ℝ, U (Icc (x-R) (x+R)) ≤ B := by
    let h := 2*R+1
    have hh : 0 < h := by dsimp [h]; linarith
    let H := volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)
    have hpos : H (Icc 0 h) ≠ 0 := by
      have hle : (A (Ioi h)) * ENNReal.ofReal h ≤ H (Icc 0 h) := by
        change _ ≤ (volume.withDensity _) (Icc 0 h)
        rw [withDensity_apply _ measurableSet_Icc]
        calc
          _ = ∫⁻ _ : ℝ in Icc 0 h, A (Ioi h) ∂volume := by
            rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]
          _ ≤ _ := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := h))] with t ht
            rw [if_pos ht.1]
            exact measure_mono (Ioi_subset_Ioi ht.2)
      exact ne_of_gt ((pos_iff_ne_zero.mpr (mul_ne_zero (hUnbounded h) (ENNReal.ofReal_pos.mpr hh).ne')).trans_le hle)
    let B := ENNReal.ofReal (2*h) / H (Icc 0 h)
    refine ⟨B, ENNReal.div_ne_top ENNReal.ofReal_ne_top hpos, ?_⟩
    intro x
    have hsub : Icc (x-R) (x+R) ⊆ Ioc (x-R-1) ((x-R-1)+h) := by
      intro z hz
      obtain ⟨ha,hb⟩ := hz
      constructor
      · change x-R-1 < z
        linarith
      · change z ≤ x-R-1+h
        dsimp [h]; linarith
    apply (measure_mono hsub).trans
    apply (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inr ENNReal.ofReal_ne_top)).mpr
    exact hRect (x-R-1) h hh

  have translatedTriangleWithUniformLocalMassIsBoundedUniformContinuousV1
      (U : Measure ℝ) (l : ℝ) (hl : 0 < l)
      (B : ENNReal) (hB : B ≠ ⊤)
      (hMass : ∀ x : ℝ, U (Icc (x-(l+2)) (x+(l+2))) ≤ B) :
      let F := fun x z : ℝ => max 0 (l+1 - |x-z|)
      let G := fun x : ℝ => ∫ z, F x z ∂U
      (∀ x, Integrable (F x) U) ∧ UniformContinuous G ∧
        (∀ x, 0 ≤ G x ∧ G x ≤ B.toReal * (l+1)) ∧
        ∀ x : ℝ, (U (Ioc x (x+l))).toReal ≤ G x := by
    classical
    let F (x z : ℝ) := max 0 (l+1 - |x-z|)
    let G (x : ℝ) := ∫ z, F x z ∂U
    let S (x : ℝ) := Icc (x-(l+2)) (x+(l+2))
    have hS (x : ℝ) : MeasurableSet (S x) := measurableSet_Icc
    have hfS (x : ℝ) : U (S x) ≠ ⊤ := ne_top_of_le_ne_top hB (hMass x)
    have hFnn (x z : ℝ) : 0 ≤ F x z := le_max_left _ _
    have hFmax (x z : ℝ) : F x z ≤ l+1 :=
      max_le (by linarith) (sub_le_self _ (abs_nonneg _))
    have hOut (x z v : ℝ) (hn : z ∉ S x) (hv : |x-v| ≤ 1) : F v z = 0 := by
      apply max_eq_left
      change l+1 - |v-z| ≤ 0
      have h' : ¬ (x-(l+2) ≤ z ∧ z ≤ x+(l+2)) := hn
      rw [abs_le] at hv
      rcases not_and_or.mp h' with h|h
      · have ha := le_abs_self (v-z); linarith
      · have ha := neg_le_abs (v-z); linarith
    have hFmeas (x : ℝ) : Measurable (F x) := by dsimp [F]; fun_prop
    have hBind (x z : ℝ) : F x z ≤ (S x).indicator (fun _ => l+1) z := by
      by_cases hz : z ∈ S x
      · rw [indicator_of_mem hz]; exact hFmax x z
      · rw [indicator_of_notMem hz,hOut x z x hz (by simp)]
    have hInd (x a : ℝ) : Integrable ((S x).indicator (fun _ => a)) U :=
      (integrable_indicator_iff (hS x)).mpr (integrableOn_const (hfS x))
    have hFi (x : ℝ) : Integrable (F x) U := (hInd x (l+1)).mono' (hFmeas x).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hFnn x z)]; exact hBind x z)
    have hLip (x v z : ℝ) : |F x z - F v z| ≤ |x-v| := by
      have hAbs := abs_abs_sub_abs_le_abs_sub (x-z) (v-z)
      rw [show (x-z)-(v-z) = x-v by ring,abs_le] at hAbs
      dsimp [F]
      rw [abs_le]
      rcases le_total (l+1-|x-z|) 0 with hx|hx <;>
        rcases le_total (l+1-|v-z|) 0 with hv|hv <;>
        simp only [max_eq_left hx,max_eq_right hx,max_eq_left hv,max_eq_right hv] <;>
        constructor <;> linarith [abs_nonneg (x-v)]
    have hDiff (x v : ℝ) (h : |x-v| ≤ 1) : |G x-G v| ≤ B.toReal*|x-v| := by
      have hD (z : ℝ) : |F x z - F v z| ≤ (S x).indicator (fun _ => |x-v|) z := by
        by_cases hz : z ∈ S x
        · rw [indicator_of_mem hz]; exact hLip x v z
        · rw [indicator_of_notMem hz,hOut x z v hz h,hOut x z x hz (by simp),sub_self,abs_zero]
      change |(∫ z, F x z ∂U) - ∫ z, F v z ∂U| ≤ _
      rw [← integral_sub (hFi x) (hFi v)]
      calc
        _ ≤ ∫ z, |F x z-F v z| ∂U := abs_integral_le_integral_abs
        _ ≤ ∫ z, (S x).indicator (fun _ => |x-v|) z ∂U :=
          integral_mono ((hFi x).sub (hFi v)).abs (hInd x _) hD
        _ = (U (S x)).toReal * |x-v| := by rw [integral_indicator_const _ (hS x)]; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hB (hMass x)) (abs_nonneg _)
    change (∀ x, Integrable (F x) U) ∧ UniformContinuous G ∧ _ ∧ _
    refine ⟨hFi,?_,?_,?_⟩
    · rw [Metric.uniformContinuous_iff]
      intro ε hε
      have hD : 0 < B.toReal+1 := by positivity
      refine ⟨min 1 (ε/(B.toReal+1)), lt_min zero_lt_one (div_pos hε hD),?_⟩
      intro x v h
      simp only [Real.dist_eq,lt_min_iff] at h ⊢
      have hh := (lt_div_iff₀ hD).mp h.2
      exact (hDiff x v h.1.le).trans_lt (by nlinarith [abs_nonneg (x-v)])
    · intro x
      refine ⟨integral_nonneg (hFnn x),?_⟩
      calc
        G x ≤ ∫ z, (S x).indicator (fun _ => l+1) z ∂U :=
          integral_mono (hFi x) (hInd x _) (hBind x)
        _ = (U (S x)).toReal*(l+1) := by rw [integral_indicator_const _ (hS x)]; rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hB (hMass x)) (by linarith)
    · intro x
      let J := Ioc x (x+l)
      have hj : J ⊆ S x := fun z hz => ⟨by have := hz.1; change x-(l+2) ≤ z; linarith,
        by have := hz.2; change z ≤ x+(l+2); linarith⟩
      have hFin : U J ≠ ⊤ := ne_top_of_le_ne_top (hfS x) (measure_mono hj)
      have hOne : Integrable (J.indicator (fun _ : ℝ => (1:ℝ))) U :=
        (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const hFin)
      calc
        _ = ∫ z, J.indicator (fun _ : ℝ => (1:ℝ)) z ∂U := (integral_indicator_one measurableSet_Ioc).symm
        _ ≤ _ := by
          apply integral_mono hOne (hFi x)
          intro z
          by_cases hz : z ∈ J
          · rw [indicator_of_mem hz]
            apply le_max_of_le_right
            have h1 : x < z := hz.1
            have h2 : z ≤ x+l := hz.2
            rw [abs_of_nonpos (by linarith : x-z ≤ 0)]; linarith
          · rw [indicator_of_notMem hz]; exact hFnn x z

  have renewalTriangleNonnegativeConvolutionEquationsV1
      (U A : Measure ℝ) [SFinite U] [IsProbabilityMeasure A]
      (hFix : U = Measure.dirac (0:ℝ) + U.conv A)
      (hNorm : U.conv (volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)) =
        volume.restrict (Ici (0:ℝ))) (R : ℝ) (hR : 0 < R) :
      let J := fun x : ℝ => ∫⁻ z, ENNReal.ofReal (max 0 (R-|x-z|)) ∂U
      (∀ᶠ x in atTop, J x = ∫⁻ s, J (x-s) ∂A) ∧
        ∀ x, (∫⁻ s in Ici (0:ℝ), A (Ioi s) * J (x-s) ∂volume) ≤
          ENNReal.ofReal R * ENNReal.ofReal (2*R) := by
    classical
    let E (z : ℝ) := ENNReal.ofReal (max 0 (R-|z|))
    let J (x : ℝ) := ∫⁻ z, E (x-z) ∂U
    have hE : Measurable E := by dsimp [E]; fun_prop
    have hJ : Measurable J := by dsimp [J]; fun_prop
    have hTrans (M : Measure ℝ) [SFinite M] (x : ℝ) :
        (∫⁻ z, E (x-z) ∂U.conv M) = ∫⁻ s, J (x-s) ∂M := by
      rw [Measure.conv_comm, Measure.lintegral_conv (f := fun z : ℝ => E (x-z)) (by fun_prop)]
      apply lintegral_congr
      intro s
      apply lintegral_congr
      intro z
      congr 1
      ring
    have hT : Antitone (fun s : ℝ => A (Ioi s)) := fun _ _ h => measure_mono (Ioi_subset_Ioi h)
    let T (s : ℝ) := if 0 ≤ s then A (Ioi s) else 0
    have hTm : Measurable T := by
      change Measurable ((Ici (0:ℝ)).indicator (fun s : ℝ => A (Ioi s)))
      exact hT.measurable.indicator measurableSet_Ici
    change (∀ᶠ x in atTop, J x = ∫⁻ s, J (x-s) ∂A) ∧ _
    constructor
    · filter_upwards [eventually_ge_atTop R] with x hx
      have hz : E (x-0) = 0 := by
        simp only [E,sub_zero,abs_of_nonneg (hR.le.trans hx),max_eq_left (sub_nonpos.mpr hx),ENNReal.ofReal_zero]
      calc
        J x = ∫⁻ z, E (x-z) ∂(Measure.dirac 0 + U.conv A) := by change (∫⁻ z, E (x-z) ∂U) = _; conv_lhs => rw [hFix]
        _ = ∫⁻ z, E (x-z) ∂U.conv A := by rw [lintegral_add_measure,lintegral_dirac, hz,zero_add] <;> fun_prop
        _ = _ := hTrans A x
    · intro x
      change (∫⁻ s in Ici (0:ℝ), A (Ioi s)*J (x-s) ∂volume) ≤ _
      have hEq : (∫⁻ s in Ici (0:ℝ), A (Ioi s)*J (x-s) ∂volume) =
          ∫⁻ s, J (x-s) ∂volume.withDensity T := by
        rw [lintegral_withDensity_eq_lintegral_mul volume hTm (g := fun s : ℝ => J (x-s)) (by fun_prop)]
        rw [← lintegral_indicator measurableSet_Ici]
        apply lintegral_congr
        intro s
        by_cases h : 0 ≤ s
        · rw [indicator_of_mem (mem_Ici.mpr h)]; simp [T,h]
        · rw [indicator_of_notMem (mt mem_Ici.mp h)]; simp [T,h]
      rw [hEq,← hTrans (volume.withDensity T) x]
      change (∫⁻ z, E (x-z) ∂U.conv (volume.withDensity _)) ≤ _
      rw [hNorm]
      calc
        _ ≤ (∫⁻ z, E (x-z) ∂volume) := lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ∫⁻ z, (Icc (x-R) (x+R)).indicator (fun _ => ENNReal.ofReal R) z ∂volume := by
          apply lintegral_mono
          intro z
          by_cases hz : z ∈ Icc (x-R) (x+R)
          · rw [indicator_of_mem hz]
            exact ENNReal.ofReal_le_ofReal (max_le hR.le (sub_le_self _ (abs_nonneg _)))
          · rw [indicator_of_notMem hz]
            have hu : R ≤ |x-z| := by
              by_contra! hh
              rw [abs_lt] at hh
              exact hz ⟨by linarith, by linarith⟩
            change ENNReal.ofReal (max 0 (R-|x-z|)) ≤ 0
            rw [max_eq_left (sub_nonpos.mpr hu), ENNReal.ofReal_zero]
        _ = _ := by
          rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
          congr 2
          ring
  obtain ⟨hUnb,hGap⟩ := infinitePositiveRenewalMeanGivesStrictLaplaceGapV1 A hSupport hMean
  let U := Kyprianou.Ch05.renewalMeasure A
  let H := volume.withDensity (fun t : ℝ => if 0 ≤ t then A (Ioi t) else 0)
  have hNorm : U.conv H = volume.restrict (Ici (0:ℝ)) := renewalConvolvedWithIntegratedTailEqualsPositiveLebesgueV1 A hSupport hGap
  have hFix : U = Measure.dirac 0 + U.conv A := positiveLaplaceGapGivesRenewalEquationV1 A hGap
  obtain ⟨B,hB,hMass⟩ := normalizedRenewalBoundsAllTranslatedCompactWindowsV1 A U hUnb
    (fun x h hh => renewalTailConvolutionGivesUniformIntervalBoundV1 U H hNorm x h hh) (l+2) (by linarith)
  letI : IsLocallyFiniteMeasure U := ⟨fun x => ⟨Icc (x-(l+2)) (x+(l+2)), Icc_mem_nhds (by linarith) (by linarith),
    (hMass x).trans_lt (lt_top_iff_ne_top.mpr hB)⟩⟩
  let R := l+1
  have hR : 0 < R := by dsimp [R]; linarith
  let F (x z : ℝ) := max 0 (R-|x-z|)
  let G (x : ℝ) := ∫ z, F x z ∂U
  let J (x : ℝ) := ∫⁻ z, ENNReal.ofReal (F x z) ∂U
  obtain ⟨hFi,hUC,hRange,hDom⟩ := translatedTriangleWithUniformLocalMassIsBoundedUniformContinuousV1 U l hl B hB hMass
  have hG (x : ℝ) : 0 ≤ G x ∧ G x ≤ B.toReal*R := hRange x
  obtain ⟨hHarm,hTest⟩ := renewalTriangleNonnegativeConvolutionEquationsV1 U A hFix hNorm R hR
  have hJ (x : ℝ) : ENNReal.ofReal (G x) = J x :=
    ofReal_integral_eq_lintegral_ofReal (hFi x) (Eventually.of_forall fun z => le_max_left 0 _)
  let c := (B.toReal*R+1)⁻¹
  have hc : 0 < c := inv_pos.mpr (by positivity)
  let Z (x : ℝ) := c * G x
  have hZ (x : ℝ) : 0 ≤ Z x ∧ Z x ≤ 1 := by
    refine ⟨mul_nonneg hc.le (hG x).1,?_⟩
    change (B.toReal*R+1)⁻¹ * G x ≤ 1
    rw [mul_comm,← div_eq_mul_inv,div_le_one (by positivity)]
    linarith [(hG x).2]
  refine ⟨Z,c,c⁻¹,ENNReal.ofReal c * (ENNReal.ofReal R * ENNReal.ofReal (2*R)), hc,inv_pos.mpr hc,
    (fun x => rfl),?_,hZ,?_,?_,?_,?_⟩
  · have hm : UniformContinuous (fun y : ℝ => c*y) := by
      rw [Metric.uniformContinuous_iff]
      intro ε hε
      refine ⟨ε/c, div_pos hε hc,?_⟩
      intro x y h
      rw [Real.dist_eq] at h
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hc]
      simpa [mul_comm] using (lt_div_iff₀ hc).mp h
    exact hm.comp hUC
  · intro x
    change _ ≤ c⁻¹*(c*G x)
    simpa [← mul_assoc,hc.ne'] using hDom x
  · filter_upwards [hHarm] with x hx
    have hGi : Integrable (fun s => G (x-s)) A :=
      (integrable_const (B.toReal*R)).mono' ((hUC.continuous.comp (continuous_const.sub continuous_id)).measurable.aestronglyMeasurable)
        (Eventually.of_forall fun s => by rw [Real.norm_eq_abs,abs_of_nonneg (hG (x-s)).1]; exact (hG (x-s)).2)
    have hGnn := Eventually.of_forall (f := ae A) (fun s : ℝ => (hG (x-s)).1)
    have hEq : ENNReal.ofReal (G x) = ENNReal.ofReal (∫ s, G (x-s) ∂A) := by
      rw [hJ,ofReal_integral_eq_lintegral_ofReal hGi hGnn]
      change J x = _
      change J x = ∫⁻ y, J (x-y) ∂A at hx
      simpa only [hJ] using hx
    have hReal := (ENNReal.ofReal_eq_ofReal_iff (hG x).1 (integral_nonneg_of_ae hGnn)).mp hEq
    change c * G x = ∫ y, c * G (x-y) ∂A
    rw [integral_const_mul,hReal]
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  · intro x
    have hpoint (s : ℝ) : A (Ioi s) * ENNReal.ofReal (Z (x-s)) =
        ENNReal.ofReal c * (A (Ioi s)*J (x-s)) := by
      change _ * ENNReal.ofReal (c * G (x-s)) = _
      rw [ENNReal.ofReal_mul hc.le,hJ]; ac_rfl
    simp_rw [hpoint]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    gcongr
    exact hTest x
