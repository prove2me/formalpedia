-- Prove2me | Theorems.hex_34.hex_db.Thm_Kyprianou_Ch06_Bridges_actualInverseClockComplexJointMeshMixedMomentV2
-- name    : Kyprianou.Ch06.Bridges.actualInverseClockComplexJointMeshMixedMomentV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:22:13.923521+00:00
-- url     : https://prove2.me/theorems/34db5e4f-6530-4d4b-a08e-092bbda5ce5b
-- title:
--   Complex joint time-height killed inverse-clock mesh mixed moment
-- statement:
--   The killed ladder rectangle law factors a mixed mesh reward with complex discount alpha on the prior inverse time and beta on its height, and real discount p on the next inverse time. The mixed expectation is the product of the one-step killed time exponent and the n-step complex joint exponent.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Theorems.hex_ae.hex_5d.Thm_Kyprianou_Ch06_actualInverseClockKilledTimeRectangleLaw
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_4d.hex_9b.Thm_Kyprianou_Ch06_Bridges_randomLevelInverseClockAEMeasurableV2
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Kyprianou.Ch06.Bridges.actualInverseClockComplexJointMeshMixedMomentV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (p : Real) (alpha beta k0 kb : Complex)
    (hK0 : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-(p:Complex)*↑((tau.untopD 0:NNReal):ℝ)) ∂P) =
        Complex.exp (-↑(s:ℝ)*k0))
    (hKB : ∀ s : NNReal,
      (∫ w, let tau := inverseLocalTime L s w
        if tau = ⊤ then (0:Complex) else Complex.exp (-( (p:Complex)+alpha)*↑((tau.untopD 0:NNReal):ℝ) -
          beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) =
        Complex.exp (-↑(s:ℝ)*kb)) :
    ∀ h : ℝ, 0 < h → ∀ n : ℕ,
      (∫ w, let tau := inverseLocalTime L (h.toNNReal*(n:NNReal)) w
        let tauNext := inverseLocalTime L (h.toNNReal*((n+1:ℕ):NNReal)) w
        if tauNext = ⊤ then (0:Complex) else
          Complex.exp (-(p:Complex)*↑((tauNext.untopD 0:NNReal):ℝ) - alpha*↑((tau.untopD 0:NNReal):ℝ) -
            beta*↑(runningMaximum X (tau.untopD 0) w)) ∂P) =
        Complex.exp (-(h:Complex)*k0)*Complex.exp (-(h:Complex)*kb)^n := by
  sorry
