-- Prove2me | Theorems.hex_33.hex_43.Thm_Kyprianou_Ch05_pairIncrementVectorLawEqV1
-- name    : Kyprianou.Ch05.pairIncrementVectorLawEqV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:01:03.704802+00:00
-- url     : https://prove2.me/theorems/3343dd21-7796-45c9-9868-56aace2b4a56
-- title:
--   pairIncrementVectorLawEqV1
-- statement:
--   Independent increment vectors have equal laws when the increment marginals agree.
-- source:
--   Kyprianou (2006), Exercise 5.4, joint Levy process path-law identification.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch05.pairIncrementVectorLawEqV1
    {Omega Lambda : Type} [MeasurableSpace Omega] [MeasurableSpace Lambda]
    (P : Measure Omega) (Q : Measure Lambda)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Omega → ℝ × ℝ) (Y : NNReal → Lambda → ℝ × ℝ)
    (hX : ∀ t, AEMeasurable (X t) P)
    (hY : ∀ t, AEMeasurable (Y t) Q)
    (hsX : ∀ s t : NNReal, P.map (fun w => X (s+t) w - X s w) = P.map (X t))
    (hsY : ∀ s t : NNReal, Q.map (fun w => Y (s+t) w - Y s w) = Q.map (Y t))
    (hiX : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => X (t i.succ) w - X (t i.castSucc) w) P)
    (hiY : ∀ (n : ℕ) (t : Fin (n+1) → NNReal), Monotone t →
      iIndepFun (fun i : Fin n => fun w => Y (t i.succ) w - Y (t i.castSucc) w) Q)
    (hLaw : ∀ t, P.map (X t) = Q.map (Y t))
    (t : ℕ → NNReal) (ht : Monotone t) (n : ℕ) :
    P.map (fun w => fun i : Fin n => X (t (i.val+1)) w - X (t i.val) w) =
    Q.map (fun w => fun i : Fin n => Y (t (i.val+1)) w - Y (t i.val) w) := by sorry
