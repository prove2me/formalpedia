-- Prove2me | solution 1 for Kyprianou.Ch07.centeredUniformLawShiftMomentsAndSpectralGapV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:55:58.757163+00:00
-- url     : https://prove2.me/submissions/5744a7a3-b505-409c-b46c-479dfebbee75

import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000


theorem solution (a : ℝ) (ha : 0 < a) :
    let U := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
    IsProbabilityMeasure U ∧ (∀ᵐ x ∂U, |x| ≤ a) ∧
      (∀ c : ℝ, let Q := U.map (fun x : ℝ => c+x)
        (∫ x, x ∂Q)=c ∧ (∫ x, x^2 ∂Q)=c^2+a^2/3 ∧ (∫ x, x^3 ∂Q)=c^3+3*c*(a^2/3)) ∧
      ∀ η : ℝ, 0 < η → ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ θ : ℝ, η ≤ |θ| → ‖charFun U θ‖ ≤ q := by
  have uniformOnCenteredIntervalCharacteristicSincV1 (a : ℝ) (ha : 0 < a) :
      let N := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
      IsProbabilityMeasure N ∧ (∀ θ : ℝ, charFun N θ = (Real.sinc (a*θ):ℂ)) := by
    let N := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
    have hV : (volume : Measure ℝ) (Icc (-a) a) = ENNReal.ofReal (2*a) := by
      rw [Real.volume_Icc,show a-(-a)=2*a by ring]
    have hA : ENNReal.ofReal (2*a) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
    have hN : IsProbabilityMeasure N := by
      constructor
      simp only [N,Measure.smul_apply,Measure.restrict_apply_univ,smul_eq_mul,hV]
      exact ENNReal.inv_mul_cancel hA ENNReal.ofReal_ne_top
    letI : IsProbabilityMeasure N := hN
    refine ⟨hN,?_⟩
    intro θ
    by_cases hθ : θ=0
    · subst θ
      change charFun N 0 = _
      rw [charFun_zero, mul_zero, Real.sinc_zero, Complex.ofReal_one]
      simp [Measure.real]
    have hθI : (θ:ℂ)*Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hθ) Complex.I_ne_zero
    have hR : 0 < 2*a := by positivity
    have hInt :
        (∫ x in (-a)..a, Complex.exp ((θ:ℂ)*Complex.I*(x:ℂ))) =
          2*(Real.sin (a*θ):ℂ)/(θ:ℂ) := by
      rw [integral_exp_mul_complex hθI]
      have h1 : (θ:ℂ)*Complex.I*(a:ℂ) = (a*θ:ℝ)*Complex.I := by push_cast; ring
      have h2 : (θ:ℂ)*Complex.I*((-a:ℝ):ℂ) = (-(a*θ):ℝ)*Complex.I := by push_cast; ring
      rw [h1,h2,Complex.exp_mul_I,Complex.exp_mul_I]
      simp only [Complex.ofReal_neg,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin]
      field_simp [Complex.ofReal_ne_zero.mpr hθ,Complex.I_ne_zero]
      ring
    rw [charFun_apply_real]
    change (∫ x, Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I) ∂N) = _
    simp only [N,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal hR.le,smul_eq_mul]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    have he : (fun x : ℝ => Complex.exp ((θ:ℂ)*(x:ℂ)*Complex.I)) =
        (fun x : ℝ => Complex.exp ((θ:ℂ)*Complex.I*(x:ℂ))) := by funext x; congr 1; ring
    rw [he,hInt,Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hθ)]
    rw [Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne',Complex.ofReal_ne_zero.mpr hθ] <;> ring
  have centeredUniformSincStrictTailV1 (a : ℝ) (ha : 0 < a) :
      (∀ θ : ℝ, θ ≠ 0 → ‖(Real.sinc (a*θ):ℂ)‖ < 1) ∧
      ∃ R : ℝ, ∀ θ : ℝ, R ≤ |θ| → ‖(Real.sinc (a*θ):ℂ)‖ ≤ 1/2 := by
    constructor
    · intro θ hθ
      have hn := mul_ne_zero ha.ne' hθ
      rw [Complex.norm_real,Real.norm_eq_abs,Real.sinc_of_ne_zero hn,abs_div]
      apply (div_lt_iff₀ (abs_pos.mpr hn)).mpr
      simpa only [one_mul] using Real.abs_sin_lt_abs hn
    refine ⟨2/a,?_⟩
    intro θ hθ
    have hA : 2 ≤ a*|θ| := by
      rw [mul_comm]
      exact (div_le_iff₀ ha).mp hθ
    have hB : 2 ≤ |a*θ| := by rwa [abs_mul,abs_of_pos ha]
    have hn : a*θ ≠ 0 := by intro h; simp only [h,abs_zero] at hB; norm_num at hB
    rw [Complex.norm_real,Real.norm_eq_abs,Real.sinc_of_ne_zero hn,abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hn)).mpr
      ((Real.abs_sin_le_one _).trans (by linarith))
  have centeredUniformPowerIntegralV1 (a : ℝ) (ha : 0 < a) (n : ℕ) :
      let U := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
      (∫ x, x^n ∂U) = (a^(n+1)-(-a)^(n+1))/((n+1:ℕ)*(2*a)) := by
    let U := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
    have ha' : 0 ≤ 2*a := by positivity
    change (∫ x, x^n ∂U) = _
    rw [show (∫ x, x^n ∂U) = (2*a)⁻¹ * (∫ x in Icc (-a) a, x^n) from by
      simp only [U,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_ofReal ha',smul_eq_mul]]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : -a ≤ a)]
    rw [integral_pow]
    push_cast
    have hn : (↑n:ℝ)+1 ≠ 0 := by positivity
    field_simp [ha.ne', hn] <;> ring
  have centeredUniformFirstThreeMomentsV1 (a : ℝ) (ha : 0 < a) :
      let U := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
      (∫ x, x ∂U) = 0 ∧ (∫ x, x^2 ∂U) = a^2/3 ∧ (∫ x, x^3 ∂U) = 0 := by
    have h1 := centeredUniformPowerIntegralV1 a ha 1
    have h2 := centeredUniformPowerIntegralV1 a ha 2
    have h3 := centeredUniformPowerIntegralV1 a ha 3
    refine ⟨?_,?_,?_⟩
    · simpa [pow_two] using h1
    · rw [h2]
      push_cast
      field_simp [ha.ne'] <;> ring
    · rw [h3]
      have he : a^4 = (-a)^4 := by ring
      norm_num only [Nat.reduceAdd]
      rw [he,sub_self,zero_div]
  have shiftedPowerMomentsOfCenteredBoundedLawV1 (P : Measure ℝ) [IsProbabilityMeasure P]
      (B a v w : ℝ) (hB : ∀ᵐ x ∂P, |x| ≤ B)
      (h1 : (∫ x, x ∂P)=0) (h2 : (∫ x, x^2 ∂P)=v) (h3 : (∫ x, x^3 ∂P)=w) :
      let Q := P.map (fun x : ℝ => a+x)
      (∫ x, x ∂Q)=a ∧ (∫ x, x^2 ∂Q)=a^2+v ∧ (∫ x, x^3 ∂Q)=a^3+3*a*v+w := by
    let Q := P.map (fun x : ℝ => a+x)
    have h (n : ℕ) : Integrable (fun x : ℝ => x^n) P := by
      apply (integrable_const (μ := P) (B^n)).mono' (by fun_prop)
      filter_upwards [hB] with x hx
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    have hI : Integrable (fun x : ℝ => x) P := by simpa only [pow_one] using h 1
    have hmap (n : ℕ) : (∫ x, x^n ∂Q) = ∫ x, (a+x)^n ∂P := by
      exact integral_map (by fun_prop) (by fun_prop)
    have hmap1 : (∫ x, x ∂Q) = ∫ x, a+x ∂P := by simpa only [pow_one] using hmap 1
    refine ⟨?_,?_,?_⟩
    · rw [hmap1,integral_add (integrable_const _) hI,h1]; simp
    · rw [hmap 2]
      simp_rw [show ∀ x : ℝ, (a+x)^2=(a^2+(2*a)*x)+x^2 by intro x; ring]
      rw [integral_add (f := fun x : ℝ => a^2 + (2*a)*x) (g := fun x : ℝ => x^2)
            ((integrable_const _).add (hI.const_mul _)) (h 2),
        integral_add (f := fun _ : ℝ => a^2) (g := fun x : ℝ => (2*a)*x)
            (integrable_const _) (hI.const_mul _),integral_const_mul,h1,h2]
      simp
    · rw [hmap 3]
      simp_rw [show ∀ x : ℝ, (a+x)^3=((a^3+(3*a^2)*x)+(3*a)*x^2)+x^3 by intro x; ring]
      rw [integral_add (f := fun x : ℝ => (a^3+(3*a^2)*x)+(3*a)*x^2) (g := fun x : ℝ => x^3)
            (((integrable_const _).add (hI.const_mul _)).add ((h 2).const_mul _)) (h 3),
        integral_add (f := fun x : ℝ => a^3+(3*a^2)*x) (g := fun x : ℝ => (3*a)*x^2)
            ((integrable_const _).add (hI.const_mul _)) ((h 2).const_mul _),
        integral_add (f := fun _ : ℝ => a^3) (g := fun x : ℝ => (3*a^2)*x)
            (integrable_const _) (hI.const_mul _),integral_const_mul,integral_const_mul,h1,h2,h3]
      simp
  have uniformStrictModulusGapAwayFromZeroV1 (z : ℝ → ℂ) (hz : Continuous z)
      (hstrict : ∀ t : ℝ, t ≠ 0 → ‖z t‖ < 1)
      (htail : ∃ R : ℝ, ∀ t : ℝ, R ≤ |t| → ‖z t‖ ≤ 1/2)
      (δ : ℝ) (hδ : 0 < δ) :
      ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ t : ℝ, δ ≤ |t| → ‖z t‖ ≤ q := by
    obtain ⟨R,hR⟩ := htail
    let B := max R δ
    let K : Set ℝ := Icc (-B) B ∩ {t | δ ≤ |t|}
    have hK : IsCompact K :=
      isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
    have hn : K.Nonempty := by
      refine ⟨δ,⟨⟨?_,le_max_right _ _⟩,?_⟩⟩
      · have he : δ ≤ B := le_max_right _ _
        linarith
      · rw [Set.mem_setOf_eq,abs_of_pos hδ]
    obtain ⟨t,ht,hmax⟩ := hK.exists_isMaxOn hn hz.norm.continuousOn
    have ht0 : t ≠ 0 := by
      intro h
      have hj : δ ≤ |t| := ht.2
      rw [h,abs_zero] at hj
      exact hδ.not_ge hj
    refine ⟨max (1/2) ‖z t‖, by positivity, max_lt (by norm_num) (hstrict _ ht0), ?_⟩
    intro s hs
    by_cases h : B ≤ |s|
    · exact (hR _ ((le_max_left _ _).trans h)).trans (le_max_left _ _)
    · have hs' : s ∈ K := ⟨abs_le.mp (le_of_not_ge h),hs⟩
      exact (hmax hs').trans (le_max_right _ _)
  let U := (ENNReal.ofReal (2*a))⁻¹ • (volume : Measure ℝ).restrict (Icc (-a) a)
  obtain ⟨hU,hUchar⟩ := uniformOnCenteredIntervalCharacteristicSincV1 a ha
  letI : IsProbabilityMeasure U := hU
  have hUae : ∀ᵐ x ∂U, |x| ≤ a := by
    have hS : ∀ᵐ x ∂U, x ∈ Icc (-a) a := by
      change U (Icc (-a) a)ᶜ = 0
      dsimp only [U]
      rw [Measure.smul_apply,Measure.restrict_apply (measurableSet_Icc.compl),
        Set.compl_inter_self,measure_empty,smul_zero]
    exact hS.mono fun _ h => abs_le.mpr h
  obtain ⟨h1,h2,h3⟩ := centeredUniformFirstThreeMomentsV1 a ha
  refine ⟨hU,hUae,?_,?_⟩
  · intro c
    simpa only [add_zero] using shiftedPowerMomentsOfCenteredBoundedLawV1 U a c (a^2/3) 0 hUae h1 h2 h3
  · intro η hη
    obtain ⟨hStrict,hTail⟩ := centeredUniformSincStrictTailV1 a ha
    simpa only [hUchar] using uniformStrictModulusGapAwayFromZeroV1
      (fun θ => (Real.sinc (a*θ):ℂ)) (by fun_prop) hStrict hTail η hη
