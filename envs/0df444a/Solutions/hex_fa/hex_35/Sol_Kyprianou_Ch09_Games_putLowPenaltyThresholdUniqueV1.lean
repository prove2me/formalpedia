-- Prove2me | solution 1 for Kyprianou.Ch09.Games.putLowPenaltyThresholdUniqueV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:38:47.154477+00:00
-- url     : https://prove2.me/submissions/c1a39104-c937-4fee-8ca0-1259095b6353

import Definitions.hex_0a.hex_e9.Def_Kyprianou_Ch09_CriticalPenalty
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- The weighted zero-scale primitive gives the unique low-penalty
threshold between the McKean barrier and the strike. This analytical
fact is independent of which payoff is used at double infinity. -/
theorem solution
    (K p r δ : ℝ) (W : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hpr : p < r) (hδ : 0 < δ)
    (hWc : ContinuousOn W (Ici (0 : ℝ))) (hWp : ∀ y : ℝ, 0 ≤ y → 0 < W y)
    (hsmall : δ < gameCriticalPenalty K p r W) :
    ∃! z : ℝ, gameLowerBarrier K p r < z ∧ z < Real.log K ∧
      gamePenaltyAt K r z W = δ := by
  let a := Real.log (r/p)
  let f := fun y : ℝ => Real.exp (-y) * W y
  let J := fun b : ℝ => K*r*∫ y in (0:ℝ)..b, f y
  have hr := hp.trans hpr
  have ha : 0 < a := Real.log_pos ((lt_div_iff₀ hp).2 (by simpa using hpr))
  have h0 : J 0 = 0 := by simp [J]
  have hf : ContinuousOn f (Ici (0:ℝ)) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn.mul hWc
  have hi : IntervalIntegrable f volume 0 a :=
    (hf.mono (fun (_ : ℝ) (hy : _ ∈ Icc (0:ℝ) a) => hy.1)).intervalIntegrable_of_Icc ha.le
  have hc : ContinuousOn J (Icc 0 a) :=
    continuousOn_const.mul (by simpa only [uIcc_of_le ha.le] using
      intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc)
  have hm : StrictMonoOn J (Icc 0 a) := by
    intro b hb c hc hbc
    have hbc' : ContinuousOn f (Icc b c) := hf.mono fun _ hy => hb.1.trans hy.1
    have h0b : IntervalIntegrable f volume 0 b := (hf.mono (fun (_ : ℝ) (hy : _ ∈ Icc (0:ℝ) b) => hy.1)).intervalIntegrable_of_Icc hb.1
    have hi' := intervalIntegral.integral_pos hbc hbc'
      (fun u hu => (mul_pos (Real.exp_pos _) (hWp u (hb.1.trans hu.1.le))).le)
      ⟨b, left_mem_Icc.mpr hbc.le, mul_pos (Real.exp_pos _) (hWp b hb.1)⟩
    dsimp [J]
    rw [← intervalIntegral.integral_add_adjacent_intervals h0b (hbc'.intervalIntegrable_of_Icc hbc.le)]
    exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ hi') (mul_pos hK hr)
  have hs : δ < J a := hsmall
  obtain ⟨b,hb,hbδ⟩ := intermediate_value_Icc ha.le hc
    (show δ ∈ Icc (J 0) (J a) from ⟨h0.symm ▸ hδ.le, hs.le⟩)
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 (fun h => by
    rw [← h, h0] at hbδ
    exact hδ.ne' hbδ.symm)
  have hba : b < a := lt_of_le_of_ne hb.2 (fun h => by
    rw [← h, hbδ] at hs
    exact (lt_irrefl _ hs))
  have hz := gameLowerBarrier_log_identity K p r hK hp hr
  let z := Real.log K - b
  have hzL : gameLowerBarrier K p r < z := by
    change gameLowerBarrier K p r < Real.log K - b
    change b < Real.log (r/p) at hba
    linarith
  have hzR : z < Real.log K := by dsimp [z]; linarith
  have hbL : Real.log K - z = b := by dsimp [z]; ring
  refine ⟨z, ⟨hzL,hzR,?_⟩, ?_⟩
  · simpa only [gamePenaltyAt, hbL] using hbδ
  · rintro u ⟨huL,huR,huδ⟩
    have hu : Real.log K - u ∈ Icc 0 a := by
      change 0 ≤ Real.log K - u ∧ Real.log K - u ≤ Real.log (r/p)
      exact ⟨by linarith, by linarith⟩
    have he : J (Real.log K-u) = δ := huδ
    have hbu := hm.injOn hu hb (he.trans hbδ.symm)
    dsimp [z]
    linarith
