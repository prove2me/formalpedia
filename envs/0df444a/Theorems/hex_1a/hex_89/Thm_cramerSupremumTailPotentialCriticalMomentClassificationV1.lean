-- Prove2me | Theorems.hex_1a.hex_89.Thm_cramerSupremumTailPotentialCriticalMomentClassificationV1
-- name    : cramerSupremumTailPotentialCriticalMomentClassificationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:20:30.630321+00:00
-- url     : https://prove2.me/theorems/1a89d619-afa6-5246-ae17-30b078b6e352
-- title:
--   cramerSupremumTailPotentialCriticalMomentClassificationV1
-- statement:
--   Automatically extracted helper theorem cramerSupremumTailPotentialCriticalMomentClassificationV1 from oversized parent candidate 1ea7ba10ffb01d82f49bfccf63e3d85d6591fc6382f67189684734e7a777f044.
-- source:
--   candidate-decomposition:d2046ece-fa10-5792-87a8-8f39c2f86557:1ea7ba10ffb01d82f49bfccf63e3d85d6591fc6382f67189684734e7a777f044

import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Mathlib
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Kyprianou.Ch06 Kyprianou.Ch05
open scoped Topology

theorem cramerSupremumTailPotentialCriticalMomentClassificationV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X)
    (hDown : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
    (ν : ℝ) (hν : 0 < ν) (hOne : (∫ w, Real.exp (ν * X 1 w) ∂P) = 1)
    (U : Measure ℝ) [IsFiniteMeasure U] (hS : U (Iio 0) = 0)
    (q : ℝ) (hq : 0 < q)
    (hTail : ∀ x : ℝ, 0 ≤ x → P {w | Kyprianou.Ch05.PassageFinite X (fun _ => (⊤ : WithTop NNReal)) x w} =
      ENNReal.ofReal q * U (Ioi x)) :
    (∀ h : ℝ, 0 < h → (∫⁻ y, ENNReal.ofReal (Real.exp (-(-ν+h)*y)) ∂U) ≠ ⊤) ∧
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(-ν)*y)) ∂U) = ⊤ := by sorry
