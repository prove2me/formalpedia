-- Prove2me | solution 1 for Kyprianou.Ch07.finiteMeanContinuousTimeLevyStrongLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:10:27.830814+00:00
-- url     : https://prove2.me/submissions/1f43f6c8-b3b8-4170-b68a-9f5e1ac4f806

import Theorems.hex_89.hex_26.Thm_Kyprianou_Ch06_realLevyIntegerSkeletonStrongLaw
import Theorems.hex_9c.hex_c3.Thm_Kyprianou_Ch07_Bridges_unitOscillationBoundsCadlag
import Theorems.hex_4c.hex_75.Thm_Kyprianou_Ch07_Bridges_unitMeshInterpolation
import Theorems.hex_6f.hex_1d.Thm_Kyprianou_Ch07_finiteMeanUnitOscillationsSublinear
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.MeasurableSpace.Defs
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hMoment : Integrable (fun omega => |X 1 omega|) P) :
    ∀ᵐ omega ∂P,
      Tendsto (fun t : NNReal => X t omega / (t : Real))
        atTop (nhds (∫ omega, X 1 omega ∂P)) := by
  have hi : Integrable (X 1) P :=
    (integrable_norm_iff (hX.1 1).aestronglyMeasurable).mp
      (by simpa only [Real.norm_eq_abs] using hMoment)
  have hn := Kyprianou.Ch06.realLevyIntegerSkeletonStrongLaw P X hX hi
  have hb := Kyprianou.Ch07.Bridges.unitOscillationBoundsCadlag P X hX
  have hm := Kyprianou.Ch07.finiteMeanUnitOscillationsSublinear P X hX hMoment
  filter_upwards [hn, hb, hm] with w hN hB hM
  apply (Kyprianou.Ch07.Bridges.unitMeshInterpolation
    (fun t => X t w) (fun n => Kyprianou.Ch07.maximalUnitIncrement X n w) hM hB).1
  simpa only [div_eq_mul_inv, mul_comm] using hN
