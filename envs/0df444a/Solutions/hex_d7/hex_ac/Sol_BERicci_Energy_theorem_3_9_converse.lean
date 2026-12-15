-- Prove2me | solution 1 for BERicci.Energy.theorem_3_9_converse
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:10:05.668686+00:00
-- url     : https://prove2.me/submissions/db88b423-ff07-4b03-96e9-a0dd8c8de065

import Mathlib
import Definitions.hex_53.hex_22.Def_BERicci_Gamma_Setting
import Definitions.hex_2c.hex_3a.Def_BERicci_Energy_Conditions

open MeasureTheory Filter Topology BERicci.Energy
open scoped ENNReal

lemma slope_le_one_of_lip {X : Type*} [MetricSpace X] (f : X → ℝ) (hf : LipschitzWith 1 f) (x : X) :
    BERicci.Gamma.slope f x ≤ 1 := by
  unfold BERicci.Gamma.slope
  refine Filter.limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun y => ?_)
  rw [ENNReal.ofReal_le_one]
  have h := hf.dist_le_mul y x
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist y x) with h0 | h0
  · rw [← h0, div_zero]; exact zero_le_one
  · rw [div_le_one h0]; exact h

lemma isLC_of_lip {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (m : Measure X) (E : (X → ℝ) → ℝ≥0∞) (hEDb : EDb m E) (f : X → ℝ) (hf : LipschitzWith 1 f)
    (hb : Bornology.IsBounded (Function.support f)) : BERicci.Gamma.IsLC m E f :=
  hEDb f ⟨1, hf⟩ (slope_le_one_of_lip f hf) hb

theorem solution {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    (m : Measure X) (E : (X → ℝ) → ℝ≥0∞) (hE : BERicci.Gamma.IsDirichletForm m E) (hloc : BERicci.Gamma.IsStronglyLocal m E)
    (S : ℝ → ℝ) (hS : BERicci.Gamma.IsTruncProfile S)
    (hMD : MD m) (hEDa : EDa m E) (hEDb : EDb m E) :
    BERicci.Gamma.IsEnergyMeasureSpace m E S ∧ ∀ x₁ x₂ : X, edist x₁ x₂ = BERicci.Gamma.intrinsicDist m E x₁ x₂ := by
  have hdist : ∀ x y : X, BERicci.Gamma.intrinsicDist m E x y = edist x y := by
    intro x y
    apply le_antisymm
    · unfold BERicci.Gamma.intrinsicDist
      refine iSup₂_le fun ψ hψ => ?_
      have h := (hEDa ψ hψ).dist_le_mul y x
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h
      rw [edist_dist, dist_comm]
      exact ENNReal.ofReal_le_ofReal h
    · set ψ : X → ℝ := fun z => max (dist x y - dist x z) 0 with hψdef
      have hlip : LipschitzWith 1 ψ := by
        refine LipschitzWith.of_dist_le_mul fun z w => ?_
        simp only [hψdef, Real.dist_eq, NNReal.coe_one, one_mul]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        have := abs_dist_sub_le z w x
        rw [dist_comm z x, dist_comm w x] at this
        rw [show dist x y - dist x z - (dist x y - dist x w) = -(dist x z - dist x w) by ring, abs_neg]
        exact this
      have hb : Bornology.IsBounded (Function.support ψ) := by
        refine (Metric.isBounded_closedBall (x := x) (r := dist x y)).subset ?_
        intro z hz
        simp only [Function.mem_support, hψdef] at hz
        rw [Metric.mem_closedBall, dist_comm]
        by_contra hc
        push Not at hc
        exact hz (max_eq_right (by linarith))
      have hLC := isLC_of_lip m E hEDb ψ hlip hb
      unfold BERicci.Gamma.intrinsicDist
      refine le_iSup₂_of_le ψ hLC ?_
      simp only [hψdef, dist_self, sub_zero, sub_self, max_self]
      rw [edist_dist, max_eq_left dist_nonneg, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
  refine ⟨⟨hE, hloc, hMD.1, ?_, hdist⟩, fun x₁ x₂ => (hdist x₁ x₂).symm⟩
  have hSlip : LipschitzWith 1 S := by
    have hd : Differentiable ℝ S := hS.1.differentiable one_ne_zero
    refine lipschitzWith_of_nnnorm_deriv_le hd fun r => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs]
    exact hS.2.2.2 r
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨fun _ => 0, continuous_const, fun _ => le_rfl, fun k _ => ?_⟩
    obtain ⟨hc, h⟩ := isLC_of_lip m E hEDb (fun x => BERicci.Gamma.Sk S k ((fun _ => (0:ℝ)) x))
      (LipschitzWith.of_dist_le_mul fun a _ => isEmptyElim a)
      (Bornology.IsBounded.all _)
    exact h
  · refine ⟨fun x => dist x x₀, continuous_id.dist continuous_const, fun _ => dist_nonneg, fun k hk => ?_⟩
    have hlip : LipschitzWith 1 (fun x => BERicci.Gamma.Sk S k (dist x x₀)) := by
      refine LipschitzWith.of_dist_le_mul fun a b => ?_
      simp only [BERicci.Gamma.Sk, Real.dist_eq, NNReal.coe_one, one_mul]
      have h1 := hSlip.dist_le_mul (dist a x₀ / k) (dist b x₀ / k)
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
      rw [← mul_sub, abs_mul, abs_of_pos hk]
      rw [← sub_div, abs_div, abs_of_pos hk] at h1
      calc k * |S (dist a x₀ / k) - S (dist b x₀ / k)| ≤ k * (|dist a x₀ - dist b x₀| / k) :=
            mul_le_mul_of_nonneg_left h1 hk.le
        _ = |dist a x₀ - dist b x₀| := by field_simp
        _ ≤ dist a b := abs_dist_sub_le _ _ _
    have hb : Bornology.IsBounded (Function.support (fun x => BERicci.Gamma.Sk S k (dist x x₀))) := by
      refine (Metric.isBounded_closedBall (x := x₀) (r := 3 * k)).subset ?_
      intro z hz
      simp only [Function.mem_support, BERicci.Gamma.Sk] at hz
      rw [Metric.mem_closedBall]
      by_contra hc
      push Not at hc
      apply hz
      rw [hS.2.2.1 _ (by rw [abs_of_nonneg (div_nonneg dist_nonneg hk.le), le_div_iff₀ hk]; linarith), mul_zero]
    obtain ⟨hc, h⟩ := isLC_of_lip m E hEDb _ hlip hb
    exact h
