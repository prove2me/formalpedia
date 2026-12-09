-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.occupationDiscountGlobalExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:48:33.098996+00:00
-- url     : https://prove2.me/submissions/98ff7241-7fa3-4c7e-a8d8-5d0046d262ba

import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Theorems.hex_35.hex_4d.Thm_Renaud2019_Parisian_Bridges_occupationDiscountAbsolutelyContinuous
import Mathlib.Analysis.Calculus.MeanValue

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let B (t : ℝ) :=
      Real.exp (-q*(max 0 t)-p*(Renaud2019.Parisian.negativeOccupation U t.toNNReal ω).toReal)
    B 0 = 1 ∧ (∀ t, 0 ≤ B t ∧ B t ≤ 1) ∧ Continuous B ∧
      LipschitzOnWith ((p+q).toNNReal) B (Ici 0) ∧
      ∀ᵐ t : ℝ, 0 < t →
        HasDerivAt B (-(q+(if U t.toNNReal ω < 0 then p else 0))*B t) t := by
  dsimp only
  let A (t : ℝ) := (Renaud2019.Parisian.negativeOccupation U t.toNNReal ω).toReal
  let B₀ (t : ℝ) := Real.exp (-q*t-p*A t)
  let B (t : ℝ) := Real.exp (-q*(max 0 t)-p*A t)
  have he (t : ℝ) : B t = B₀ (max 0 t) := by
    have H : (max 0 t).toNNReal = t.toNNReal := by
      by_cases ht : 0 ≤ t
      · rw [max_eq_right ht]
      · rw [max_eq_left (le_of_not_ge ht),Real.toNNReal_zero,
          Real.toNNReal_eq_zero.mpr (le_of_not_ge ht)]
    unfold B B₀ A
    rw [H]
  have hB := (Renaud2019.Parisian.Bridges.occupationDiscountAbsolutelyContinuous U ω hU p q 0 hp hq le_rfl).1
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hEmpty : {s : ℝ | 0 < s ∧ s ≤ (0:ℝ) ∧ U s.toNNReal ω < 0} = ∅ := by
      ext t
      simp only [mem_ofPred_eq,mem_empty_iff_false]
      exact ⟨fun h => h.1.not_ge h.2.1,False.elim⟩
    simp only [B,A,Renaud2019.Parisian.negativeOccupation,max_self,Real.toNNReal_zero,
      NNReal.coe_zero,hEmpty,measure_empty,ENNReal.toReal_zero,mul_zero,sub_zero,Real.exp_zero]
  · intro t
    refine ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr ?_⟩
    have h₀ : 0 ≤ A t := ENNReal.toReal_nonneg
    exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq)
      (le_max_left 0 t)).trans (mul_nonneg hp h₀))
  · change Continuous B
    rw [show B = B₀ ∘ (fun t : ℝ => max 0 t) from funext he]
    apply ContinuousOn.comp_continuous hB.continuousOn (continuous_const.max continuous_id)
    exact fun t => le_max_left 0 t
  · change LipschitzOnWith ((p+q).toNNReal) B (Ici 0)
    apply (lipschitzOnWith_iff_dist_le_mul).2
    intro s hs t ht
    rw [he s,he t,max_eq_right hs,max_eq_right ht]
    exact (lipschitzOnWith_iff_dist_le_mul.mp hB) s hs t ht
  · have hder := (Renaud2019.Parisian.Bridges.occupationDiscountDerivative U ω hU p q).2
    filter_upwards [hder] with t ht ht'
    have hAeq : B₀ =ᶠ[𝓝 t] B := by
      filter_upwards [Ioi_mem_nhds ht'] with s hs
      simp only [B,B₀,max_eq_right (mem_Ioi.mp hs).le]
    have H := (ht ht').congr_of_eventuallyEq hAeq.symm
    change HasDerivAt B (-(q+(if U t.toNNReal ω < 0 then p else 0))*B t) t
    simpa only [← hAeq.eq_of_nhds] using H
