-- Prove2me | Theorems.hex_32.hex_38.Thm_Kyprianou_Ch05_pairWholePathLawEqOfMarginalsV1
-- name    : Kyprianou.Ch05.pairWholePathLawEqOfMarginalsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:53:44.2548+00:00
-- url     : https://prove2.me/theorems/3238baa0-8627-561d-bbc7-76950f1c1575
-- title:
--   pairWholePathLawEqOfMarginalsV1
-- statement:
--   Joint marginal laws and stationary independent vector increments determine the entire joint path law.
-- source:
--   Kyprianou (2006), Exercise 5.4

import Mathlib
import Theorems.hex_33.hex_43.Thm_Kyprianou_Ch05_pairIncrementVectorLawEqV1
import Theorems.hex_1b.hex_67.Thm_Kyprianou_Ch05_pairGridLawEqOfIncrementLawV1
import Theorems.hex_43.hex_46.Thm_Kyprianou_Ch05_genericWholePathLawEqV1
import Theorems.hex_6f.hex_65.Thm_AvramDividend_Classical_finite_time_set_has_monotone_zero_started_grid
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.pairWholePathLawEqOfMarginalsV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Omega → ℝ × ℝ) (Y : NNReal → Lambda → ℝ × ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) Q)
    (hzX : X 0 = fun _ => 0) (hzY : Y 0 = fun _ => 0)
    (hsX : ∀ s t : NNReal, P.map (fun w => X (s+t) w - X s w) = P.map (X t))
    (hsY : ∀ s t : NNReal, Q.map (fun w => Y (s+t) w - Y s w) = Q.map (Y t))
    (hiX : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => X (t i.succ) w - X (t i.castSucc) w) P)
    (hiY : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => Y (t i.succ) w - Y (t i.castSucc) w) Q)
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (hpX : AEMeasurable (fun w t => X t w) P)
    (hpY : AEMeasurable (fun w t => Y t w) Q) :
    P.map (fun w t => X t w) = Q.map (fun w t => Y t w) := by sorry
