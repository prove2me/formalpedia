-- Prove2me | solution 1 for NullConeJT.ads_proper_distance
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T05:17:15.991404+00:00
-- url     : https://prove2.me/submissions/e0da98e6-7e69-4191-86ef-8955eadde6c7

import Theorems.hex_ac.hex_1e.Thm_NullConeJT_global_ads_chart_and_incoming_null_rays
import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set NullConeJT

theorem solution (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS)
    (cornerDomain : σS < Real.pi / 2) :
    ∀ τ,
      (∀ σ, |σ| < Real.pi / 2 →
        sliceSpeed L τ σ = L / Real.cos σ ∧
        properDistance L τ σ = L * (∫ s in 0..σ, (Real.cos s)⁻¹) ∧
        properDistance L τ σ = L * Real.arsinh (Real.tan σ) ∧
        HasDerivAt (properDistance L τ) (L / Real.cos σ) σ ∧
        properDistance L τ (-σ) = -properDistance L τ σ) ∧
      diamondWidth L σS = 2 * properDistance L τ σS := by
  intro τ
  let F : ℝ → ℝ := fun s => L * Real.arsinh (Real.tan s)
  have chart := NullConeJT.global_ads_chart_and_incoming_null_rays L σS radius cornerPos cornerDomain
  have cosPos (s : ℝ) (hs : |s| < Real.pi / 2) : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo (abs_lt.mp hs)
  have speed (time s : ℝ) (hs : |s| < Real.pi / 2) :
      sliceSpeed L time s = L / Real.cos s := by
    have hmetric : adsClockMetric L (time, s) (0, 1) (0, 1) = L ^ 2 / Real.cos s ^ 2 := by
      simpa [adsClockMetric] using (chart.1 (time, s) hs).2.1 (0, 1)
    unfold sliceSpeed
    rw [hmetric, ← div_pow, Real.sqrt_sq (div_nonneg radius.le (cosPos s hs).le)]
  have primitive (s : ℝ) (hs : |s| < Real.pi / 2) : HasDerivAt F (L / Real.cos s) s := by
    have c := cosPos s hs
    have square : 1 + Real.tan s ^ 2 = (Real.cos s)⁻¹ ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [c.ne']
      nlinarith [Real.cos_sq_add_sin_sq s]
    have root : Real.sqrt (1 + Real.tan s ^ 2) = (Real.cos s)⁻¹ := by
      rw [square, Real.sqrt_sq (inv_nonneg.mpr c.le)]
    have derivative := ((Real.hasDerivAt_arsinh (Real.tan s)).comp s
      (Real.hasDerivAt_tan c.ne')).const_mul L
    have coefficient : L * ((Real.sqrt (1 + Real.tan s ^ 2))⁻¹ * (1 / Real.cos s ^ 2)) =
        L / Real.cos s := by
      rw [root]
      field_simp [c.ne']
    rw [coefficient] at derivative
    exact derivative
  have segment (a b : ℝ) (ha : |a| < Real.pi / 2) (hb : |b| < Real.pi / 2) :
      uIcc a b ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro x hx
    change min a b ≤ x ∧ x ≤ max a b at hx
    exact ⟨(lt_min (abs_lt.mp ha).1 (abs_lt.mp hb).1).trans_le hx.1,
      hx.2.trans_lt (max_lt (abs_lt.mp ha).2 (abs_lt.mp hb).2)⟩
  have integralMetric (time a b : ℝ) (ha : |a| < Real.pi / 2) (hb : |b| < Real.pi / 2) :
      (∫ s in a..b, sliceSpeed L time s) = F b - F a := by
    have hdir (s : ℝ) (hs : s ∈ uIcc a b) : |s| < Real.pi / 2 :=
      abs_lt.mpr (segment a b ha hb hs)
    have hz : ∀ s ∈ uIcc a b, Real.cos s ≠ 0 := fun s hs => (cosPos s (hdir s hs)).ne'
    have hc : ContinuousOn (fun s => L / Real.cos s) (uIcc a b) :=
      continuousOn_const.div Real.continuous_cos.continuousOn hz
    calc
      (∫ s in a..b, sliceSpeed L time s) = ∫ s in a..b, L / Real.cos s :=
        intervalIntegral.integral_congr (fun s hs => speed time s (hdir s hs))
      _ = F b - F a := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => primitive s (hdir s hs)) hc.intervalIntegrable
  have zeroStrip : |(0 : ℝ)| < Real.pi / 2 := by simpa using half_pos Real.pi_pos
  have closed (time s : ℝ) (hs : |s| < Real.pi / 2) : properDistance L time s = F s := by
    change (∫ t in 0..s, sliceSpeed L time t) = F s
    rw [integralMetric time 0 s zeroStrip hs]
    simp [F]
  have oddPrimitive (s : ℝ) : F (-s) = -F s := by
    simp [F, Real.tan_neg, Real.arsinh_neg]
  refine ⟨?_, ?_⟩
  · intro s hs
    refine ⟨speed τ s hs, ?_, closed τ s hs, ?_, ?_⟩
    · unfold properDistance
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t ht =>
        (speed τ t (abs_lt.mpr (segment 0 s zeroStrip hs ht))).trans (div_eq_mul_inv L _)
    · have neighborhood : ∀ᶠ t in nhds s, |t| < Real.pi / 2 :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds hs
      exact (primitive s hs).congr_of_eventuallyEq (neighborhood.mono fun t ht => closed τ t ht)
    · rw [closed τ (-s) (by simpa using hs), closed τ s hs, oddPrimitive]
  · have hs : |σS| < Real.pi / 2 := by simpa [abs_of_pos cornerPos] using cornerDomain
    unfold diamondWidth
    rw [integralMetric 0 (-σS) σS (by simpa using hs) hs, closed τ σS hs, oddPrimitive]
    ring
