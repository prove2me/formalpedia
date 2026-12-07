-- Prove2me | Theorems.hex_08.hex_37.Thm_Kyprianou_Ch10_LampertiRepair_normalized_history_stable_under_common_versions
-- name    : Kyprianou.Ch10.LampertiRepair.normalized_history_stable_under_common_versions
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:32:46.216851+00:00
-- url     : https://prove2.me/theorems/0837f15f-e7e7-5af1-8512-302640034e82
-- title:
--   Original normalized compensation is preserved by a common measurable version
-- statement:
--   Almost-sure equality at all times preserves the stopped integral on every earlier event; nonnegative interval and positive-time set integrals agree.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Process.Filtration

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.normalized_history_stable_under_common_versions {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration Time m) (U : Mass → Ω → Mass) (V : Time → Ω → Mass) (L L' : Ω → Mass)
    (hVers : ∀ᵐ w ∂P, (∀ t : Time, V t w = U t w) ∧ L' w = L w)
    (T : Mechanism.Parameters)
    (hOrig : ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[F a] A →
      let S (v : Time) (w : Ω) :=
        (expNegMass q (U v w)).toReal - Mechanism.psi T q *
          ∫ u in Ioc (0 : ℝ) (min (v : Mass) (L w)).toReal,
            (expNegMass q (U (ENNReal.ofReal u) w)).toReal
      (∫ w in A, S a w ∂P) = ∫ w in A, S b w ∂P) :
    ∀ q : Time, 0 < q → ∀ a b : Time, a ≤ b →
      ∀ A : Set Ω, MeasurableSet[F a] A →
      let S (v : Time) (w : Ω) :=
        (expNegMass q (V v w)).toReal - Mechanism.psi T q *
          ∫ u in (0:ℝ)..(min (v : Mass) (L' w)).toReal,
            (expNegMass q (V (Real.toNNReal u) w)).toReal
      (∫ w in A, S b w ∂P) = ∫ w in A, S a w ∂P := by sorry
