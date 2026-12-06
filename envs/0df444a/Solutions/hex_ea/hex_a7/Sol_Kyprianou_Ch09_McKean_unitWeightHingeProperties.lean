-- Prove2me | solution 1 for Kyprianou.Ch09.McKean.unitWeightHingeProperties
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T18:25:35.286158+00:00
-- url     : https://prove2.me/submissions/26747875-a269-437c-b8f6-b70eb2298d19

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Positive bounded weights give a Lipschitz convex average of put payoffs,
with a strictly positive normalisation and exact affine value up to unit strike. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → ℝ)
    (hA : AEMeasurable A μ) (hRange : ∀ᵐ ω ∂μ, 0 < A ω ∧ A ω ≤ 1) :
    let m := ∫ ω, A ω ∂μ
    let H := fun y : ℝ => ∫ ω, max (1 - y * A ω) 0 ∂μ
    0 < m ∧ m ≤ 1 ∧ ConvexOn ℝ Set.univ H ∧ LipschitzWith 1 H ∧
      (∀ y : ℝ, y ≤ 1 → H y = 1 - y * m) ∧
      (∀ y : ℝ, max (1 - y * m) 0 ≤ H y) := by
  dsimp only
  let G := fun (y : ℝ) (ω : Ω) => max (1 - y * A ω) 0
  have hGMeas (y : ℝ) : AEMeasurable (G y) μ :=
    ((aemeasurable_const.sub (aemeasurable_const.mul hA)).max aemeasurable_const)
  have hAI : Integrable A μ := by
    apply (integrable_const (1 : ℝ)).mono' hA.aestronglyMeasurable
    filter_upwards [hRange] with ω hω
    simpa [Real.norm_eq_abs, abs_of_pos hω.1] using hω.2
  have hGI (y : ℝ) : Integrable (G y) μ := by
    apply (integrable_const (1 + |y|)).mono' (hGMeas y).aestronglyMeasurable
    filter_upwards [hRange] with ω hω
    have hyA : |y * A ω| ≤ |y| := by
      rw [abs_mul, abs_of_pos hω.1]
      calc
        |y| * A ω ≤ |y| * 1 := mul_le_mul_of_nonneg_left hω.2 (abs_nonneg y)
        _ = |y| := mul_one _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    apply max_le
    · linarith [neg_abs_le (y * A ω)]
    · linarith [abs_nonneg y]
  have hm : 0 < ∫ ω, A ω ∂μ :=
    (integral_pos_iff_support_of_nonneg_ae
      (hRange.mono fun _ hω => hω.1.le) hAI).mpr <| by
        have hae : ∀ᵐ ω ∂μ, ω ∈ Function.support A :=
          hRange.mono fun _ hω => ne_of_gt hω.1
        have hnull : μ (Set.univ \ Function.support A) = 0 := by
          rw [show Set.univ \ Function.support A = {ω | ω ∉ Function.support A} by
            ext ω; simp]
          exact ae_iff.mp hae
        rw [measure_eq_measure_of_null_sdiff (Set.subset_univ _) hnull, measure_univ]
        exact zero_lt_one
  have hM : (∫ ω, A ω ∂μ) ≤ 1 := by
    simpa using integral_mono_ae hAI (integrable_const (1 : ℝ))
      (hRange.mono fun _ hω => hω.2)
  refine ⟨hm, hM, ?_, ?_, ?_, ?_⟩
  · apply integral_convexOn_of_integrand_ae (convex_univ : Convex ℝ (Set.univ : Set ℝ))
    · exact Filter.Eventually.of_forall fun ω => by
        refine ⟨convex_univ, ?_⟩
        intro x _ y _ a b ha hb hab
        simp only [smul_eq_mul]
        apply max_le
        · calc
            1 - (a * x + b * y) * A ω = a * (1 - x * A ω) +
                b * (1 - y * A ω) := by linear_combination -hab
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
        · exact add_nonneg (mul_nonneg ha (le_max_right _ _))
            (mul_nonneg hb (le_max_right _ _))
    · exact fun y _ => hGI y
  · apply LipschitzWith.mk_one
    intro x y
    change dist (∫ ω, G x ω ∂μ) (∫ ω, G y ω ∂μ) ≤ dist x y
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub (hGI x) (hGI y)]
    have h := norm_integral_le_of_norm_le_const
      (μ := μ) (f := fun ω => G x ω - G y ω) (C := ‖x - y‖) (by
        filter_upwards [hRange] with ω hω
        have hmax (a b : ℝ) : max a 0 ≤ max b 0 + |a - b| := by
          apply max_le
          · linarith [le_max_left b 0, le_abs_self (a - b)]
          · exact add_nonneg (le_max_right b 0) (abs_nonneg _)
        have hdiff : |(1 - x * A ω) - (1 - y * A ω)| ≤ |x - y| := by
          rw [show (1 - x * A ω) - (1 - y * A ω) = (y - x) * A ω by ring,
            abs_mul, abs_sub_comm y x, abs_of_pos hω.1]
          simpa using mul_le_mul_of_nonneg_left hω.2 (abs_nonneg (x - y))
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
        have hl := hmax (1 - x * A ω) (1 - y * A ω)
        have hr := hmax (1 - y * A ω) (1 - x * A ω)
        rw [abs_sub_comm] at hr
        dsimp only [G]
        constructor <;> linarith)
    simpa [Measure.real_def] using h
  · intro y hy
    calc
      (∫ ω, G y ω ∂μ) = ∫ ω, (1 - y * A ω) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hRange] with ω hω
        have hle : y * A ω ≤ 1 := by
          calc
            y * A ω ≤ 1 * A ω := mul_le_mul_of_nonneg_right hy hω.1.le
            _ ≤ 1 := by simpa using hω.2
        exact max_eq_left (sub_nonneg.mpr hle)
      _ = _ := by rw [integral_sub (integrable_const _) (hAI.const_mul y), integral_const_mul]; simp
  · intro y
    apply max_le
    · have hi := integral_mono (μ := μ)
        ((integrable_const (1 : ℝ)).sub (hAI.const_mul y)) (hGI y)
        (fun ω => le_max_left (1 - y * A ω) 0)
      change (∫ ω, (1 - y * A ω) ∂μ) ≤ ∫ ω, G y ω ∂μ at hi
      rw [integral_sub (integrable_const _) (hAI.const_mul y), integral_const_mul] at hi
      simpa using hi
    · exact integral_nonneg fun _ => le_max_right _ _
