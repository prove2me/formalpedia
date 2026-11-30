-- Prove2me | Theorems.hex_2b.hex_72.Thm_Kyprianou_Ch06_discreteGeometricSignPersistence
-- name    : Kyprianou.Ch06.discreteGeometricSignPersistence
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:47:59.144883+00:00
-- url     : https://prove2.me/theorems/2b72c78e-8b37-5887-b4f4-5872ca0169a1
-- title:
--   Strict and weak geometric sign persistence
-- statement:
--   The geometric horizon probabilities of staying nonpositive or strictly negative at all positive epochs are the exponentials of the corresponding negative discounted sign-probability sums.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Theorems.hex_4c.hex_2a.Thm_Kyprianou_Ch06_geometricTimeRandomWalkSignedFactorsWithTies
import Theorems.hex_d4.hex_75.Thm_Kyprianou_Ch06_signedZeroEpochRealProbability
import Theorems.hex_4c.hex_68.Thm_Kyprianou_Ch06_finiteWalkMaximumSelectorEvents
open MeasureTheory Set Kyprianou.Ch06
open scoped ENNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem discreteGeometricSignPersistence {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (S : Nat → Omega → Real) (Gamma : Omega → Nat)
    (p : Real) (hp : 0<p ∧ p<1)
    (hS : ∀ n, Measurable (S n)) (hGamma : Measurable Gamma)
    (hZero : ∀ᵐ w ∂P, S 0 w=0)
    (hRect : ∀ (k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i} =
        ∏ i : Fin k, P {w | S 1 w∈A i})
    (hGeo : ∀ n : Nat, P {w | Gamma w=n}=ENNReal.ofReal (p*(1-p)^n))
    (hInd : ∀ (n k : Nat) (A : Fin k → Set Real), (∀ i, MeasurableSet (A i)) →
      P {w | Gamma w=n ∧ (∀ i : Fin k, S (i.val+1) w-S i.val w∈A i)} =
        P {w | Gamma w=n}*P {w | ∀ i : Fin k, S (i.val+1) w-S i.val w∈A i}) :
    ((P {w | ∀ j : Nat, 0<j → j≤Gamma w → S j w≤0}).toReal =
      Real.exp (-(∑' n : Nat, (1-p)^(n+1)/(n+1:Real)*(P {w | 0<S (n+1) w}).toReal))) ∧
    ((P {w | ∀ j : Nat, 0<j → j≤Gamma w → S j w<0}).toReal =
      Real.exp (-(∑' n : Nat, (1-p)^(n+1)/(n+1:Real)*(P {w | 0≤S (n+1) w}).toReal))) := by
  sorry
end Kyprianou.Ch06
