-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realLevyFixedTimeLeftContinuousV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:16:57.559628+00:00
-- url     : https://prove2.me/submissions/a8d527b2-6a57-43bd-b508-1405fc457f6c

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_11.hex_df.Thm_Kyprianou_Ch03_levyNoFixedTimeJumpV1
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The Chapter 6 Lévy interface inherits the deterministic-time no-jump
result from the proved Chapter 3 theorem through zero-time normalisation. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (t : NNReal) (ht : 0 < t) :
    ∀ᵐ w ∂P, ContinuousWithinAt (fun s => X s w) (Iio t) t := by
  let Y : NNReal → Omega → Real := fun s w => if s = 0 then 0 else X s w
  have hY : ProbabilityTheory.IsLevyProcess Y P :=
    Bridges.realLevySourceToPublished P X hX
  have hj := Kyprianou.Ch03.levyNoFixedTimeJumpV1 P Y hY t ht
  filter_upwards [hj,hX.2.1,hX.2.2.2.2] with w hw hz hc
  have hEq : (fun s => Y s w) = (fun s => X s w) := by
    funext s
    by_cases hs : s = 0
    · subst s
      simp [Y,hz]
    · simp [Y,hs]
  change Function.leftLim (fun s => Y s w) t = Y t w at hw
  rw [hEq] at hw
  have hEqT := congrFun hEq t
  change Y t w = X t w at hEqT
  rw [hEqT] at hw
  have hleft := (hc t).2.resolve_left ht.ne'
  have hlim := tendsto_leftLim_of_tendsto hleft
  rw [hw] at hlim
  exact hlim
