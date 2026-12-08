-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.tilted_renewal_power_convolution
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T11:38:56.363663+00:00
-- url     : https://prove2.me/submissions/6502ecd2-c01c-489b-afd3-dc328301bdd3

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set
open scoped Convolution
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (θ : ℝ) (n : ℕ) :
    (fun x => Real.exp (-θ*x) * LoeffenRenaud2010.renewalPower f (n+1) x) =
    ((Ioi (0 : ℝ)).indicator (fun y => Real.exp (-θ*y)*f y)) ⋆[ContinuousLinearMap.mul ℝ ℝ]
      (fun x => Real.exp (-θ*x)*LoeffenRenaud2010.renewalPower f n x) := by
  let R := LoeffenRenaud2010.renewalPower f n
  have hneg (z : ℝ) (hz : z < 0) : R z = 0 := by
    cases n <;> simp [R,LoeffenRenaud2010.renewalPower,not_le.mpr hz]
  funext x
  rw [convolution_def]
  change Real.exp (-θ*x) * LoeffenRenaud2010.renewalPower f (n+1) x =
    ∫ y, ((Ioi (0 : ℝ)).indicator (fun y => Real.exp (-θ*y)*f y) y) *
      (Real.exp (-θ*(x-y))*R (x-y))
  by_cases hx : 0 ≤ x
  · simp only [LoeffenRenaud2010.renewalPower,if_pos hx]
    rw [intervalIntegral.integral_of_le hx,← integral_const_mul,
      ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae (ae_of_all _ ?_)
    intro y
    by_cases hy : 0 < y
    · by_cases hyx : y ≤ x
      · rw [indicator_of_mem (show y ∈ Ioc 0 x from ⟨hy,hyx⟩),
          indicator_of_mem (show y ∈ Ioi 0 from hy)]
        change Real.exp (-θ*x) * (R (x-y)*f y) =
          Real.exp (-θ*y)*f y*(Real.exp (-θ*(x-y))*R (x-y))
        rw [show -θ*x = -θ*y+(-θ*(x-y)) by ring,Real.exp_add]
        ring
      · simp [Set.indicator_of_notMem (show y ∉ Ioc 0 x from fun h => hyx h.2),
          Set.indicator_of_mem hy,hneg (x-y) (sub_neg.mpr (lt_of_not_ge hyx))]
    · simp [Set.indicator_of_notMem (show y ∉ Ioc 0 x from fun h => hy h.1),
        Set.indicator_of_notMem (show y ∉ Ioi 0 from hy)]
  · simp only [LoeffenRenaud2010.renewalPower,if_neg hx,mul_zero]
    symm
    apply integral_eq_zero_of_ae
    refine ae_of_all _ (fun y => ?_)
    dsimp only
    by_cases hy : 0 < y
    · rw [hneg (x-y) (by linarith [lt_of_not_ge hx])]
      simp
    · simp [indicator_of_notMem (show y ∉ Ioi 0 from hy)]
