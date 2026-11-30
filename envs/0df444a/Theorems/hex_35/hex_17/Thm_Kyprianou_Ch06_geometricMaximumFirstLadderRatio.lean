-- Prove2me | Theorems.hex_35.hex_17.Thm_Kyprianou_Ch06_geometricMaximumFirstLadderRatio
-- name    : Kyprianou.Ch06.geometricMaximumFirstLadderRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T13:09:05.260844+00:00
-- url     : https://prove2.me/theorems/3517be08-a27c-5b2d-8bca-50a89dc74100
-- title:
--   Geometric maximum and first-ladder transform ratio
-- statement:
--   Use the strict-record renewal recurrence, geometric record marginal, weighted selector integral and first-ladder transform expansion.
-- source:
--   Kyprianou (2006), Exercise 6.9, pp. 334–336

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Theorems.hex_31.hex_ac.Thm_Kyprianou_Ch06_defectiveRenewalSeriesRatio
import Theorems.hex_bf.hex_09.Thm_Kyprianou_Ch06_firstStrictLadderEpochCriterion
import Theorems.hex_2b.hex_49.Thm_Kyprianou_Ch06_strictRecordLadderRenewalCoefficients
import Theorems.hex_1f.hex_69.Thm_Kyprianou_Ch06_weightedConsecutiveIncrementBlocks
open MeasureTheory Set Filter Function Classical
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Kyprianou.Ch06
theorem geometricMaximumFirstLadderRatio {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma K : Omega → Nat)
    (N : Omega → WithTop Nat) (rho : ENNReal)
    (p : Real) (hp : 0 < p ∧ p < 1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hK : Measurable K) (hKle : ∀ w, K w ≤ Gamma w)
    (hN : Measurable N) (hNdef : ∀ w, N w = sInf ((fun n : Nat => (n : WithTop Nat)) ''
      {n : Nat | 0 < n ∧ 0 < S n w}))
    (hRho : rho = P {w | K w=0})
    (hZero : ∀ᵐ w ∂P, S 0 w = 0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i} =
        ∏ i : Fin k, P {w | S 1 w ∈ A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w = n} = ENNReal.ofReal (p*(1-p)^n))
    (hGeoIndependent : ∀ (n k : Nat) (A : Fin k → Set Real),
      (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w = n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i)} =
        P {w | Gamma w = n} * P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w ∈ A i})
    (hCriterion : ∀ w k l, Gamma w = k+l → (K w = k ↔
      (∀ j : Nat, j < k → S j w < S k w) ∧
      (∀ j : Nat, 0 < j → j ≤ l → S (k+j) w-S k w ≤ 0))) :
    ∀ s theta : Real, 0<s → s<1 →
      (∫ w, (↑(s^K w):Complex)*Complex.exp (Complex.I*(↑(theta*S (K w) w):Complex)) ∂P) =
      (↑rho.toReal:Complex) / (1-∫ w, if N w=⊤ then 0 else
        (↑(((1-p)*s)^(N w).untopD 0):Complex)*Complex.exp (Complex.I*(↑(theta*S ((N w).untopD 0) w):Complex)) ∂P) := by
  sorry
end Kyprianou.Ch06
