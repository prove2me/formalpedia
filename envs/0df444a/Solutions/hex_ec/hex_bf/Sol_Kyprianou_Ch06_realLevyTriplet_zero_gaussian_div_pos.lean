-- Prove2me | solution 1 for Kyprianou.Ch06.realLevyTriplet_zero_gaussian_div_pos
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:32:15.11934+00:00
-- url     : https://prove2.me/submissions/485a3970-47b9-4296-84a8-2cffbcde4022

import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_32.hex_53.Thm_ProbabilityTheory_integrable_levyCompensatedIntegrand

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

open Kyprianou.Ch06

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (b : ℝ) (ν : Measure ℝ)
    (hX : IsLevyKhintchineTriplet P X b 0 ν) (a : ℝ) (ha : 0 < a) :
    ∃ b' : ℝ, IsLevyKhintchineTriplet P (fun t ω => X t ω / a)
      b' 0 (ν.map fun z : ℝ => z / a) := by
  let K : ℝ → ℝ → ℂ := fun ξ z =>
    Complex.exp (Complex.I * (↑(ξ * z) : ℂ)) - 1 -
        (if |z| < 1 then Complex.I * (↑(ξ * z) : ℂ) else 0)
  have integrable_K {ν : Measure ℝ} (hν : IsLevyMeasure ν) (ξ : ℝ) :
      Integrable (K ξ) ν := by
    have he : K ξ = levyCompensatedIntegrand ξ := by
      funext z
      have H : (z : ℂ) * (ξ : ℂ) * Complex.I =
          Complex.I * (↑(ξ * z) : ℂ) := by push_cast; ring
      by_cases hz : |z| < 1 <;> simp [K, levyCompensatedIntegrand, H, hz]
    rw [he]
    exact integrable_levyCompensatedIntegrand hν ξ
  have levyMeasure_div_pos {ν : Measure ℝ} (hν : IsLevyMeasure ν)
      (a : ℝ) (ha : 0 < a) : IsLevyMeasure (ν.map fun z : ℝ => z / a) := by
    let g : ℝ → ℝ := fun z => z / a
    change IsLevyMeasure (ν.map g)
    have hg : Measurable g := by dsimp [g]; fun_prop
    have hzero : g ⁻¹' {(0 : ℝ)} = {0} := by ext z; simp [g, div_eq_zero_iff, ha.ne']
    refine ⟨?_, ?_⟩
    · rw [Measure.map_apply hg (measurableSet_singleton _), hzero]; exact hν.1
    · let M : ℝ := max 1 (a⁻¹ ^ 2)
      have hM : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
      have hb (z : ℝ) : min 1 (g z ^ 2) ≤ M * min 1 (z ^ 2) := by
        by_cases hz : z ^ 2 ≤ 1
        · rw [min_eq_right hz]
          calc
            min 1 (g z ^ 2) ≤ g z ^ 2 := min_le_right _ _
            _ = a⁻¹ ^ 2 * z ^ 2 := by simp only [g, div_eq_mul_inv, mul_pow]; ring
            _ ≤ M * z ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg z)
        · rw [min_eq_left (le_of_lt (lt_of_not_ge hz)), mul_one]
          exact (min_le_left _ _).trans (le_max_left _ _)
      have hm : Measurable (fun z : ℝ => ENNReal.ofReal (min 1 (z ^ 2))) := by fun_prop
      rw [lintegral_map hm hg]
      calc
        (∫⁻ z, ENNReal.ofReal (min 1 (g z ^ 2)) ∂ν) ≤
            ∫⁻ z, ENNReal.ofReal M * ENNReal.ofReal (min 1 (z ^ 2)) ∂ν := by
          apply lintegral_mono
          intro z
          simpa only [ENNReal.ofReal_mul hM] using ENNReal.ofReal_le_ofReal (hb z)
        _ < ⊤ := by
          rw [lintegral_const_mul _ hm]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.2
  let g : ℝ → ℝ := fun z => z / a
  let μ := ν.map g
  have hg : Measurable g := by dsimp [g]; fun_prop
  have hν : IsLevyMeasure ν := ⟨hX.1, hX.2.1⟩
  have hμ : IsLevyMeasure μ := levyMeasure_div_pos hν a ha
  have hgK (ξ : ℝ) : Integrable (fun z => K ξ (g z)) ν :=
    (integrable_map_measure (integrable_K hμ ξ).aestronglyMeasurable hg.aemeasurable).1
      (integrable_K hμ ξ)
  let C : ℝ → ℂ := fun z => K (1 / a) z - K 1 (g z)
  have hC : Integrable C ν := (integrable_K hν (1 / a)).sub (hgK 1)
  have hphase (ξ z : ℝ) : ξ / a * z = ξ * g z := by
    dsimp [g]; ring
  have hC_re (z : ℝ) : (C z).re = 0 := by
    dsimp [C, K]
    rw [hphase 1 z]
    split_ifs <;> simp [Complex.mul_re]
  let J := ∫ z, C z ∂ν
  have hJre : J.re = 0 := by
    change RCLike.re (∫ z, C z ∂ν) = 0
    rw [← integral_re hC]
    change (∫ z, (C z).re ∂ν) = 0
    simp only [hC_re, integral_zero]
  have hJ : J = Complex.I * (J.im : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hJre]
  have hCscale (ξ z : ℝ) : K (ξ / a) z - K ξ (g z) = (ξ : ℂ) * C z := by
    dsimp [C, K]
    rw [hphase ξ z, hphase 1 z, one_mul]
    push_cast
    split_ifs <;> ring
  have hdiff (ξ : ℝ) :
      (∫ z, K (ξ / a) z ∂ν) - (∫ z, K ξ z ∂μ) = (ξ : ℂ) * J := by
    change _ - (∫ z, K ξ z ∂ν.map g) = _
    rw [integral_map hg.aemeasurable (integrable_K hμ ξ).aestronglyMeasurable,
      ← integral_sub (integrable_K hν (ξ / a)) (hgK ξ)]
    simp_rw [hCscale, integral_const_mul, J]
  refine ⟨b / a + J.im, hμ.1, hμ.2, ?_, ?_⟩
  · exact integrable_K hμ
  · intro t ξ
    have hprev := hX.2.2.2 t (ξ / a)
    change (∫ ω, Complex.exp (Complex.I * (↑((ξ / a) * X t ω) : ℂ)) ∂P) =
      Complex.exp ((↑(t : ℝ) : ℂ) *
        (Complex.I * (↑(b * (ξ / a)) : ℂ) - ((((((0 : ℝ≥0) : ℝ) * (ξ / a) ^ 2) / 2 : ℝ)) : ℂ) +
          ∫ z, K (ξ / a) z ∂ν)) at hprev
    change (∫ ω, Complex.exp (Complex.I * (↑(ξ * g (X t ω)) : ℂ)) ∂P) =
      Complex.exp ((↑(t : ℝ) : ℂ) *
        (Complex.I * (↑((b / a + J.im) * ξ) : ℂ) - ((((((0 : ℝ≥0) : ℝ) * ξ ^ 2) / 2 : ℝ)) : ℂ) +
          ∫ z, K ξ z ∂μ))
    simp_rw [← hphase]
    rw [hprev]
    apply congrArg Complex.exp
    apply congrArg (fun c : ℂ => (↑(t : ℝ) : ℂ) * c)
    have hdi := (hdiff ξ).trans (congrArg (fun z : ℂ => (ξ : ℂ) * z) hJ)
    rw [sub_eq_iff_eq_add.mp hdi]
    push_cast
    ring

