-- Prove2me | Theorems.hex_2b.hex_49.Thm_Kyprianou_Ch06_strictRecordLadderRenewalCoefficients
-- name    : Kyprianou.Ch06.strictRecordLadderRenewalCoefficients
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:28:05.234129+00:00
-- url     : https://prove2.me/theorems/2b4980cd-6324-5e3c-b214-3a8b15a6d5f0
-- title:
--   Strict record and first ladder renewal coefficients
-- statement:
--   The strict-record characteristic coefficients satisfy the first ascending ladder renewal equation. Partition at the first positive epoch and factor the independent increment blocks; sum the mutually exclusive terms.
-- source:
--   Kyprianou (2006), Exercise 6.9, solution pp. 334–336

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Order.Lattice.Nat
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Classical
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem strictRecordLadderRenewalCoefficients {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (hS : ∀ n, Measurable (S n))
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hRect : ∀ n : Nat, ∀ B : Fin n → Set Real, (∀ i, MeasurableSet (B i)) →
      P {w | ∀ i : Fin n, S (i.val+1) w - S i.val w ∈ B i} =
        ∏ i : Fin n, P {w | S 1 w ∈ B i})
    (theta : Real) :
    let a : Nat → Complex := fun j =>
      ∫ w, if 0 < S (j+1) w ∧ (∀ i : Nat, 0 < i → i < j+1 → S i w ≤ 0)
        then Complex.exp (Complex.I * (↑(theta*S (j+1) w) : Complex)) else 0 ∂P
    let b : Nat → Complex := fun n =>
      ∫ w, if ∀ i : Nat, i < n → S i w < S n w
        then Complex.exp (Complex.I * (↑(theta*S n w) : Complex)) else 0 ∂P
    b 0 = 1 ∧ (∀ n : Nat, b (n+1) = ∑ j ∈ Finset.range (n+1), a j * b (n-j)) := by
  sorry
end Kyprianou.Ch06
