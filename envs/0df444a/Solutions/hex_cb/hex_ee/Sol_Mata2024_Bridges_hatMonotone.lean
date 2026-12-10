-- Prove2me | solution 1 for Mata2024.Bridges.hatMonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T15:06:15.849887+00:00
-- url     : https://prove2.me/submissions/e3297720-a857-4710-a716-ef43140a2e0e

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

-- PROVE2ME TARGET PREAMBLE END
private theorem affineGrowth {E : Type} (f : ℝ → E → ℝ) (i : E) (β : ℝ)
    (hc : ContinuousOn (fun x => f x i) (Ici 0))
    (C : ℝ) (hC : ∀ x ≥ 0, |f x i| ≤ C*(1+x)) :
    Continuous (fun x => affineExtend β f x i) ∧
      ∀ x, |affineExtend β f x i| ≤ (max C 0 + |β|)*(1+|x|) := by
  have HC : 0 ≤ C := by simpa using (abs_nonneg (f 0 i)).trans (hC 0 le_rfl)
  have he (x : ℝ) : affineExtend β f x i = f (max 0 x) i + β * min x 0 := by
    by_cases h : x ≤ 0
    · simp [affineExtend,h,max_eq_left h,min_eq_left h,add_comm]
    · have h' : 0 ≤ x := (lt_of_not_ge h).le
      simp [affineExtend,h,max_eq_right h',min_eq_right h']
  refine ⟨?_,?_⟩
  · have h₁ : Continuous (fun x => f (max 0 x) i) :=
      hc.comp_continuous (continuous_const.max continuous_id) (fun x => le_max_left 0 x)
    have h₂ : Continuous (fun x : ℝ => β * min x 0) :=
      continuous_const.mul (continuous_id.min continuous_const)
    apply Continuous.congr (h₁.add h₂)
    intro x
    exact (he x).symm
  · intro x
    rw [he,max_eq_left HC]
    have hm : max 0 x ≤ |x| := max_le (abs_nonneg x) (le_abs_self x)
    have hn : |min x 0| ≤ |x| := by
      by_cases h : x ≤ 0
      · simp [min_eq_left h]
      · simp [min_eq_right (lt_of_not_ge h).le]
    calc
      _ ≤ |f (max 0 x) i| + |β * min x 0| := abs_add_le _ _
      _ ≤ C*(1+|x|) + |β| * |x| := by
        rw [abs_mul]
        exact add_le_add ((hC _ (le_max_left _ _)).trans (mul_le_mul_of_nonneg_left (by linarith) HC))
          (mul_le_mul_of_nonneg_left hn (abs_nonneg _))
      _ ≤ (C+|β|)*(1+|x|) := by nlinarith [abs_nonneg β]

private theorem convolutionGrowth (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun z : ℝ => z) μ) (g : ℝ → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : 0 ≤ C) (hG : ∀ y, |g y| ≤ C*(1+|y|)) :
    (∀ x, Integrable (fun z => g (x+z)) μ) ∧
    Continuous (fun x => ∫ z,g (x+z) ∂μ) ∧
    ∀ x ≥ 0, |∫ z,g (x+z) ∂μ| ≤ (C*(1+∫ z,|z| ∂μ))*(1+x) := by
  have hz : Integrable (fun z : ℝ => |z|) μ := hμ.abs
  let A (x z : ℝ) := C*(1+|x|+|z|)
  have hAi (x : ℝ) : Integrable (A x) μ :=
    ((integrable_const (1+|x|)).add hz).const_mul C
  have hbound (x z : ℝ) : |g (x+z)| ≤ A x z :=
    (hG _).trans (mul_le_mul_of_nonneg_left (by linarith [abs_add_le x z]) hC)
  have hm (x : ℝ) : Continuous (fun z => g (x+z)) := hg.comp (continuous_const.add continuous_id)
  have hi (x : ℝ) : Integrable (fun z => g (x+z)) μ :=
    (hAi x).mono' (hm x).aestronglyMeasurable (ae_of_all _ (fun z => by simpa [Real.norm_eq_abs] using hbound x z))
  refine ⟨hi,?_,?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    apply tendsto_integral_filter_of_dominated_convergence (fun z => C*(2+|x|+|z|))
    · exact Eventually.of_forall (fun u => (hm u).aestronglyMeasurable)
    · have hn : ∀ᶠ u in 𝓝 x, u ∈ Metric.ball x 1 :=
        Metric.ball_mem_nhds x zero_lt_one
      filter_upwards [hn] with u hu
      have H : |u-x| < 1 := by simpa [Metric.mem_ball,Real.dist_eq] using hu
      have hu' : |u| ≤ 1+|x| := by
        have h := abs_add_le (u-x) x
        rw [sub_add_cancel] at h
        linarith
      exact ae_of_all _ fun z => by
        rw [Real.norm_eq_abs]
        exact (hbound u z).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    · exact ((integrable_const (2+|x|)).add hz).const_mul C
    · exact ae_of_all _ fun z => (hg.comp (continuous_id.add continuous_const)).continuousAt
  · intro x hx
    have H := norm_integral_le_of_norm_le (f := fun z => g (x+z)) (hAi x) (ae_of_all _ fun z => by
      simpa only [Real.norm_eq_abs] using hbound x z)
    rw [Real.norm_eq_abs] at H
    refine H.trans ?_
    have hZ : 0 ≤ ∫ z,|z| ∂μ := integral_nonneg (fun z => abs_nonneg z)
    unfold A
    rw [integral_const_mul,integral_add (integrable_const _) hz,integral_const,probReal_univ,one_smul,abs_of_nonneg hx]
    nlinarith [mul_nonneg hC (mul_nonneg hx hZ)]


theorem solution {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E] [MeasurableSpace E]
    (S : SwitchingModel E Ω) (hS : SwitchStanding S) (β : ℝ)
    (f h : ℝ → E → ℝ) (hf : Bspace f) (hh : Bspace h)
    (hab : ∀ x ≥ 0, ∀ i, f x i ≤ h x i) (x : ℝ) (i : E) :
    hat S β f x i ≤ hat S β h x i := by
  classical
  unfold hat
  apply Finset.sum_le_sum
  intro j hj
  have hij := (Finset.mem_filter.mp hj).2
  have H := hS.1.2.2.1 i
  obtain ⟨hr,hμ⟩ := H.2.2.2.2 j hij.symm
  letI : IsProbabilityMeasure (S.jumpLaw i j) := hμ
  have hi (g : ℝ → E → ℝ) (hg : Bspace g) :
      Integrable (fun z => affineExtend β g (x+z) j) (S.jumpLaw i j) := by
    obtain ⟨C,hC⟩ := (hg j).2
    obtain ⟨hcont,hB⟩ := affineGrowth g j β (hg j).1 C hC
    exact (convolutionGrowth (S.jumpLaw i j) (hS.2.2 i j hij.symm)
      (fun z => affineExtend β g z j) hcont (max C 0 + |β|) (by positivity) hB).1 x
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hr H.2.2.2.1.le)
  refine integral_mono (hi f hf) (hi h hh) ?_
  intro z
  by_cases hx : x+z ≤ 0
  · simpa only [affineExtend,if_pos hx,add_le_add_iff_left] using hab 0 le_rfl j
  · simpa only [affineExtend,if_neg hx] using hab (x+z) (lt_of_not_ge hx).le j
