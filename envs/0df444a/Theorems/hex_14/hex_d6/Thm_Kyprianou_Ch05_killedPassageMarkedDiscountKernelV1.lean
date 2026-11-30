-- Prove2me | Theorems.hex_14.hex_d6.Thm_Kyprianou_Ch05_killedPassageMarkedDiscountKernelV1
-- name    : Kyprianou.Ch05.killedPassageMarkedDiscountKernelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:24:48.034526+00:00
-- url     : https://prove2.me/theorems/14d62ddc-a5e7-5ad5-aca0-cdf8174e9030
-- title:
--   killedPassageMarkedDiscountKernelV1
-- statement:
--   Independent exponential survival and the universal measurable right evaluation give the discounted distribution of the stopped value at a strict passage clock, including exact creeping.
-- source:
--   Kyprianou (2006), Chapter 5, Lemma 5.10

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.killedPassageMarkedDiscountKernelV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta)
    (T : ℝ × (NNReal → ℝ) → ENNReal) (hTm : Measurable T)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ) (hEm : Measurable E)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) →
      ∀ t, E (f,t) = f t)
    (x : ℝ) (hx : 0 < x) (B : Set ℝ) (hB : MeasurableSet B) :
    P {w | PassageFinite Y death x w ∧ Y (passageFiniteTime Y death x w) w ∈ B} =
      ∫⁻ f, if E (f,(T (x,f)).toNNReal) ∈ B ∧ T (x,f) ≠ ⊤ then
        ENNReal.ofReal (Real.exp (-eta * (T (x,f)).toReal)) else 0
        ∂(P.map (fun w t => Y t w)) := by sorry
