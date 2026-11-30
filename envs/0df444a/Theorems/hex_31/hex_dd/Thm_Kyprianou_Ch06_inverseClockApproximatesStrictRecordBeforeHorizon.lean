-- Prove2me | Theorems.hex_31.hex_dd.Thm_Kyprianou_Ch06_inverseClockApproximatesStrictRecordBeforeHorizon
-- name    : Kyprianou.Ch06.inverseClockApproximatesStrictRecordBeforeHorizon
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T19:33:28.152364+00:00
-- url     : https://prove2.me/theorems/31ddbebf-e7e0-5f93-8a44-e93f613884e8
-- title:
--   Finite inverse levels approximate every strict record before a later horizon
-- statement:
--   Almost surely each positive rational level strictly below a running maximum is reached or exceeded at a finite inverse local-time epoch before any strictly later horizon.
-- source:
--   Kyprianou (2006), Exercises 6.5 and 6.7; geometric killing on the ladder local-time mesh.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem inverseClockApproximatesStrictRecordBeforeHorizon
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    [IsProbabilityMeasure P] (X : NNReal → Omega → ℝ)
    (hX : IsRealLevyProcess P X) (L : NNReal → Omega → NNReal)
    (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L) :
    ∀ᵐ w ∂P, ∀ a b : NNReal, a < b →
      ∀ x : ℚ, 0 < x → (x:ℝ) < runningMaximum X a w →
      ∃ s : NNReal, inverseLocalTime L s w < (b:WithTop NNReal) ∧
        (x:ℝ) ≤ runningMaximum X ((inverseLocalTime L s w).untopD 0) w := by
  sorry
end Kyprianou.Ch06
