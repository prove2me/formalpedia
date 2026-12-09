-- Prove2me | solution 1 for Noba2021.Bridges.barrierRightSlopeFromRegularLowerOrigin
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:41:32.139907+00:00
-- url     : https://prove2.me/submissions/0071b910-4979-4f20-9464-745a6a2023a3

import Theorems.hex_38.hex_00.Thm_Noba2021_Bridges_rightPrimitiveSlopeAtZero
import Theorems.hex_6a.hex_b6.Thm_Noba2021_Bridges_regularLowerExitRightLimits
import Theorems.hex_5a.hex_0c.Thm_Noba2021_Bridges_barrierReserveIntegral
import Theorems.hex_72.hex_bd.Thm_Noba2021_Bridges_exitPayoffsMonotone
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (q a β : ℝ) (hq : 0<q) (ha : 0<a)
    (hDown : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0) :
    Tendsto (fun x : ℝ => (v M q β a x-v M q β a 0)/x) (𝓝[>] 0) (𝓝 β) := by
  let d (x : ℝ) := phiUp M q a x+β*phiDown M q a x
  obtain ⟨hU,hD⟩ := Noba2021.Bridges.regularLowerExitRightLimits M q a hq ha hDown
  have hd : Tendsto d (𝓝[>] (0:ℝ)) (𝓝 β) := by
    simpa only [d,mul_one,zero_add] using hU.add (hD.const_mul β)
  obtain ⟨hu,hl⟩ := Noba2021.Bridges.exitPayoffsMonotone M q a hq.le
  have hUI (x : ℝ) : IntervalIntegrable (phiUp M q a) volume 0 x := (hu.monotoneOn _).intervalIntegrable
  have hLI (x : ℝ) : IntervalIntegrable (phiDown M q a) volume 0 x := (hl.antitoneOn _).intervalIntegrable
  refine Noba2021.Bridges.rightPrimitiveSlopeAtZero (v M q β a) d a β ha
    (fun x _ => (hUI x).add ((hLI x).const_mul β)) (fun x hx => ?_) hd
  obtain ⟨hL,hR⟩ := Noba2021.Bridges.barrierReserveIntegral M hM q a 0 x hq ha le_rfl hx.1.le hx.2.le
  unfold d
  rw [intervalIntegral.integral_add (hUI x) ((hLI x).const_mul β),
    intervalIntegral.integral_const_mul,← hL,← hR]
  unfold v
  ring
