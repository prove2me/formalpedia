-- Prove2me | solution 1 for SKHessianAscent.lemma_3_14
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T04:30:57.798584+00:00
-- url     : https://prove2.me/submissions/e4833810-b3d9-4bc9-9cf0-e961241ae208

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Ω → ℝ) (hF : Integrable F P) (v : ℝ) (hv : 0 < v)
    (hmgf : ∀ s : ℝ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (F ω - ∫ x, F x ∂P))) ∂P ≤
        ENNReal.ofReal (Real.exp (v * s ^ 2 / 2)))
    (S : Set Ω) (hS : MeasurableSet S) (lam : ℝ) :
    ∫⁻ ω in S, ENNReal.ofReal (Real.exp (lam * (F ω - (∫ x in S, F x ∂P) / (P S).toReal))) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * v * lam ^ 2)) := by
  have _ := hS
  have _ := hv
  by_cases hPS0 : P S = 0
  · rw [Measure.restrict_eq_zero.mpr hPS0, lintegral_zero_measure]
    exact zero_le
  · let p : ℝ := (P S).toReal
    have hp : 0 < p := ENNReal.toReal_pos hPS0 (measure_ne_top P S)
    let μ : ℝ := ∫ x, F x ∂P
    let μS : ℝ := (∫ x in S, F x ∂P) / p
    have hexp_int : ∀ s : ℝ, Integrable (fun ω => Real.exp (s * (F ω - μ))) P := by
      intro s
      refine ⟨(Real.continuous_exp.comp_aestronglyMeasurable
        ((hF.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul s)), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
      exact (hmgf s).trans_lt ENNReal.ofReal_lt_top
    have hexp_boch : ∀ s : ℝ, ∫ ω in S, Real.exp (s * (F ω - μ)) ∂P ≤ Real.exp (v * s ^ 2 / 2) := by
      intro s
      have hfin : Integrable (fun ω => Real.exp (s * (F ω - μ))) (P.restrict S) :=
        (hexp_int s).restrict
      have h_ofReal : ENNReal.ofReal (∫ ω in S, Real.exp (s * (F ω - μ)) ∂P) =
          ∫⁻ ω in S, ENNReal.ofReal (Real.exp (s * (F ω - μ))) ∂P :=
        ofReal_integral_eq_lintegral_ofReal hfin
          (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
      have hle : ENNReal.ofReal (∫ ω in S, Real.exp (s * (F ω - μ)) ∂P) ≤
          ENNReal.ofReal (Real.exp (v * s ^ 2 / 2)) := by
        rw [h_ofReal]
        exact (setLIntegral_le_lintegral _ _).trans (hmgf s)
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hle
    let c : ℝ := 2 * lam * (μ - μS)
    have hA : Real.sqrt p * Real.exp (lam * (μ - μS)) ≤ Real.exp (v * lam ^ 2) := by
      have hint_lhs : Integrable (fun ω => 1 + (2 * lam * (μ - F ω) - c)) (P.restrict S) := by
        refine (integrable_const _).add ?_
        have hF_S : Integrable F (P.restrict S) := hF.restrict
        exact (((integrable_const μ).sub hF_S).const_mul (2 * lam)).sub (integrable_const c)
      have hint_rhs : Integrable (fun ω => Real.exp (-c) * Real.exp ((-2 * lam) * (F ω - μ)))
          (P.restrict S) :=
        (hexp_int (-2 * lam)).restrict.const_mul _
      have hmono : ∫ ω in S, (1 + (2 * lam * (μ - F ω) - c)) ∂P ≤
          ∫ ω in S, (Real.exp (-c) * Real.exp ((-2 * lam) * (F ω - μ))) ∂P := by
        refine integral_mono hint_lhs hint_rhs fun ω => ?_
        calc 1 + (2 * lam * (μ - F ω) - c)
            ≤ Real.exp (2 * lam * (μ - F ω) - c) := by
              linarith [Real.add_one_le_exp (2 * lam * (μ - F ω) - c)]
          _ = Real.exp (-c + (-2 * lam) * (F ω - μ)) := by congr 1; ring
          _ = Real.exp (-c) * Real.exp ((-2 * lam) * (F ω - μ)) := Real.exp_add _ _
      have hF_S : Integrable F (P.restrict S) := hF.restrict
      have hlhs_eval : ∫ ω in S, (1 + (2 * lam * (μ - F ω) - c)) ∂P = p := by
        rw [integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => 2 * lam * (μ - F ω) - c)
          (integrable_const _)
          ((((integrable_const μ).sub hF_S).const_mul (2 * lam)).sub (integrable_const c))]
        rw [integral_sub (f := fun ω => 2 * lam * (μ - F ω)) (g := fun _ => c)
          (((integrable_const μ).sub hF_S).const_mul (2 * lam)) (integrable_const c)]
        rw [integral_const_mul, integral_sub (f := fun _ => μ) (g := F) (integrable_const μ) hF_S]
        have h1 : ∫ _ in S, (1 : ℝ) ∂P = p := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        have hμ : ∫ _ in S, μ ∂P = p * μ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
        have hc : ∫ _ in S, c ∂P = p * c := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
        have hF_eval : ∫ ω in S, F ω ∂P = p * μS := by
          dsimp [μS]
          exact (mul_div_cancel₀ _ hp.ne').symm
        rw [h1, hμ, hc, hF_eval]
        dsimp [c]
        ring
      have hrhs_eval : ∫ ω in S, (Real.exp (-c) * Real.exp ((-2 * lam) * (F ω - μ))) ∂P ≤
          Real.exp (-c) * Real.exp (2 * v * lam ^ 2) := by
        rw [integral_const_mul]
        have hbound := hexp_boch (-2 * lam)
        have hexp_eq : v * (-2 * lam) ^ 2 / 2 = 2 * v * lam ^ 2 := by ring
        rw [hexp_eq] at hbound
        exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      have hpc : p * Real.exp c ≤ Real.exp (2 * v * lam ^ 2) := by
        have h1 : p ≤ Real.exp (-c) * Real.exp (2 * v * lam ^ 2) := by linarith [hlhs_eval, hmono, hrhs_eval]
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos c).le
        calc p * Real.exp c ≤ Real.exp (-c) * Real.exp (2 * v * lam ^ 2) * Real.exp c := h2
          _ = (Real.exp (-c) * Real.exp c) * Real.exp (2 * v * lam ^ 2) := by ring
          _ = Real.exp (2 * v * lam ^ 2) := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      have hsq : (Real.sqrt p * Real.exp (lam * (μ - μS))) ^ 2 ≤ (Real.exp (v * lam ^ 2)) ^ 2 := by
        calc (Real.sqrt p * Real.exp (lam * (μ - μS))) ^ 2
            = Real.sqrt p ^ 2 * Real.exp (2 * (lam * (μ - μS))) := by
              rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
          _ = p * Real.exp c := by rw [Real.sq_sqrt hp.le]; dsimp [c]; ring_nf
          _ ≤ Real.exp (2 * v * lam ^ 2) := hpc
          _ = (Real.exp (v * lam ^ 2)) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (Real.exp_pos _).le] at hsqrt
    let α : ℝ := Real.exp (v * lam ^ 2) / Real.sqrt p
    have hα : 0 < α := by positivity
    have hB : ∫ ω in S, Real.exp (lam * (F ω - μ)) ∂P ≤ Real.sqrt p * Real.exp (v * lam ^ 2) := by
      have hint_lhs : Integrable (fun ω => 2 * α * Real.exp (lam * (F ω - μ))) (P.restrict S) :=
        (hexp_int lam).restrict.const_mul _
      have hint_rhs : Integrable (fun ω => α ^ 2 + Real.exp ((2 * lam) * (F ω - μ)))
          (P.restrict S) :=
        (integrable_const _).add (hexp_int (2 * lam)).restrict
      have hmono : ∫ ω in S, (2 * α * Real.exp (lam * (F ω - μ))) ∂P ≤
          ∫ ω in S, (α ^ 2 + Real.exp ((2 * lam) * (F ω - μ))) ∂P := by
        refine integral_mono hint_lhs hint_rhs fun ω => ?_
        have hexp2 : Real.exp ((2 * lam) * (F ω - μ)) = Real.exp (lam * (F ω - μ)) ^ 2 := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
        rw [hexp2]
        nlinarith [sq_nonneg (Real.exp (lam * (F ω - μ)) - α)]
      have hlhs_eval : ∫ ω in S, (2 * α * Real.exp (lam * (F ω - μ))) ∂P =
          2 * α * ∫ ω in S, Real.exp (lam * (F ω - μ)) ∂P := integral_const_mul _ _
      have hrhs_eval : ∫ ω in S, (α ^ 2 + Real.exp ((2 * lam) * (F ω - μ))) ∂P ≤
          2 * Real.exp (2 * v * lam ^ 2) := by
        rw [integral_add (integrable_const _) (hexp_int (2 * lam)).restrict]
        have hconst : ∫ _ in S, α ^ 2 ∂P = Real.exp (2 * v * lam ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
          change p * α ^ 2 = Real.exp (2 * v * lam ^ 2)
          have hsqp : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
          have hexp2 : Real.exp (v * lam ^ 2) ^ 2 = Real.exp (2 * v * lam ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
          calc p * α ^ 2
              = p * (Real.exp (v * lam ^ 2) ^ 2 / Real.sqrt p ^ 2) := by dsimp [α]; rw [div_pow]
            _ = p * (Real.exp (2 * v * lam ^ 2) / p) := by rw [hsqp, hexp2]
            _ = Real.exp (2 * v * lam ^ 2) := mul_div_cancel₀ _ hp.ne'
        have hbound := hexp_boch (2 * lam)
        have hexp_eq : v * (2 * lam) ^ 2 / 2 = 2 * v * lam ^ 2 := by ring
        rw [hexp_eq] at hbound
        linarith
      have hmul : 2 * α * ∫ ω in S, Real.exp (lam * (F ω - μ)) ∂P ≤ 2 * Real.exp (2 * v * lam ^ 2) :=
        by linarith [hlhs_eval, hmono, hrhs_eval]
      have hdiv : ∫ ω in S, Real.exp (lam * (F ω - μ)) ∂P ≤
          (2 * Real.exp (2 * v * lam ^ 2)) / (2 * α) := (le_div_iff₀' (by linarith)).mpr hmul
      have hsimp : (2 * Real.exp (2 * v * lam ^ 2)) / (2 * α) =
          Real.sqrt p * Real.exp (v * lam ^ 2) := by
        have hexp2 : Real.exp (2 * v * lam ^ 2) = Real.exp (v * lam ^ 2) ^ 2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        dsimp [α]
        rw [hexp2]
        field_simp [Real.sqrt_pos.mpr hp, (Real.exp_pos (v * lam ^ 2)).ne']
      rwa [hsimp] at hdiv
    have hsplit_lint : ∫⁻ ω in S, ENNReal.ofReal (Real.exp (lam * (F ω - μS))) ∂P =
        ENNReal.ofReal (Real.exp (lam * (μ - μS))) *
          ∫⁻ ω in S, ENNReal.ofReal (Real.exp (lam * (F ω - μ))) ∂P := by
      have hfun : (fun ω => ENNReal.ofReal (Real.exp (lam * (F ω - μS)))) =
          fun ω => ENNReal.ofReal (Real.exp (lam * (μ - μS))) *
            ENNReal.ofReal (Real.exp (lam * (F ω - μ))) := by
        ext ω
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring
      rw [hfun, lintegral_const_mul'' _]
      exact ((Real.measurable_exp.comp_aemeasurable
        ((hF.aemeasurable.sub_const μ).const_mul lam)).ennreal_ofReal).restrict
    have hint_real : ∫⁻ ω in S, ENNReal.ofReal (Real.exp (lam * (F ω - μ))) ∂P =
        ENNReal.ofReal (∫ ω in S, Real.exp (lam * (F ω - μ)) ∂P) :=
      (ofReal_integral_eq_lintegral_ofReal (hexp_int lam).restrict
        (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)).symm
    change ∫⁻ ω in S, ENNReal.ofReal (Real.exp (lam * (F ω - μS))) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * v * lam ^ 2))
    rw [hsplit_lint, hint_real, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (lam * (μ - μS)) * ∫ ω in S, Real.exp (lam * (F ω - μ)) ∂P
        ≤ Real.exp (lam * (μ - μS)) * (Real.sqrt p * Real.exp (v * lam ^ 2)) :=
          mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le
      _ = (Real.sqrt p * Real.exp (lam * (μ - μS))) * Real.exp (v * lam ^ 2) := by ring
      _ ≤ Real.exp (v * lam ^ 2) * Real.exp (v * lam ^ 2) :=
          mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
      _ = Real.exp (2 * v * lam ^ 2) := by rw [← Real.exp_add]; congr 1; ring
