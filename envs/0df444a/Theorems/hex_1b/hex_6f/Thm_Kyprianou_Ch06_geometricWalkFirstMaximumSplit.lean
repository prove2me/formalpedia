-- Prove2me | Theorems.hex_1b.hex_6f.Thm_Kyprianou_Ch06_geometricWalkFirstMaximumSplit
-- name    : Kyprianou.Ch06.geometricWalkFirstMaximumSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T22:32:23.321926+00:00
-- url     : https://prove2.me/theorems/1b6f5723-5daf-569b-9a55-e49e48cf1f21
-- title:
--   First maximum split and last minimum duality
-- statement:
--   First maximum split and last minimum duality for independent geometric horizon and measurable iid increments, including ties.
-- source:
--   Kyprianou (2006), Exercises 6.8–6.9

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch06

theorem geometricWalkFirstMaximumSplit
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hSMeas : ∀ n, Measurable (S n))
    (hGammaMeas : Measurable Gamma)
    (hZero : ∀ᵐ omega ∂P, S 0 omega = 0)
    (hIncrements : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | ∀ i : Fin k,
        S ((i : Nat) + 1) omega - S (i : Nat) omega ∈ A i} =
        ∏ i : Fin k, P {omega | S 1 omega ∈ A i})
    (hGeo : ∀ n : Nat,
      P {omega | Gamma omega = n} =
        ENNReal.ofReal (p * (1 - p) ^ n))
    (hGeoIndependent : ∀ (n k : Nat)
      (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {omega | Gamma omega = n ∧
        (∀ i : Fin k, S ((i : Nat) + 1) omega -
          S (i : Nat) omega ∈ A i)} =
        P {omega | Gamma omega = n} *
        P {omega | ∀ i : Fin k,
          S ((i : Nat) + 1) omega -
            S (i : Nat) omega ∈ A i}) :
    let q : Real := 1 - p
    let high : Omega → Real := fun omega =>
      sSup ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let low : Omega → Real := fun omega =>
      sInf ((fun n : Nat => S n omega) ''
        {n : Nat | n ≤ Gamma omega})
    let G : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = high omega}
    let D : Omega → Nat := fun omega =>
      sSup {n : Nat | n ≤ Gamma omega ∧
        S n omega = low omega}
    let Gfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = high omega}
    let Dfirst : Omega → Nat := fun omega =>
      sInf {n : Nat | n ≤ Gamma omega ∧ S n omega = low omega}
    let N : Omega → WithTop Nat := fun omega =>
      sInf ((fun n : Nat => (n : WithTop Nat)) ''
        {n : Nat | 0 < n ∧ 0 < S n omega})
    let rho : ENNReal := P {omega |
      (Gamma omega : WithTop Nat) < N omega}
    (∀ A B : Set (Nat × Real), MeasurableSet A → MeasurableSet B →
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A ∧
        (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B} =
      P {omega | (Gfirst omega, S (Gfirst omega) omega) ∈ A} *
      P {omega | (Gamma omega - Gfirst omega, S (Gamma omega) omega - S (Gfirst omega) omega) ∈ B}) ∧
    (Measure.map (fun omega => (Gamma omega - Gfirst omega,
      S (Gamma omega) omega - S (Gfirst omega) omega)) P =
      Measure.map (fun omega => (D omega, S (D omega) omega)) P) := by
  sorry

end Kyprianou.Ch06
