-- Prove2me | Theorems.hex_35.hex_2f.Thm_levyFirstHitDiscountSupermultiplicativeAtNonzeroInputsV1
-- name    : levyFirstHitDiscountSupermultiplicativeAtNonzeroInputsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:43:39.171519+00:00
-- url     : https://prove2.me/theorems/352f83d5-8179-5909-95a7-7c7aa5f4d8fb
-- title:
--   Supermultiplicativity of real Lévy discounted point hits
-- statement:
--   For nonzero input levels, the discounted first hit probability of their sum is at least the product of their individual discounted probabilities. A minimal first hit realizes the first level, and a jointly measurable independent future contact realizes the second increment by strong Markov.
-- source:
--   Bretagnolle (1971), Theorems 1–3, supporting Kyprianou Chapter 7.

import Mathlib
import Theorems.hex_e5.hex_0a.Thm_universalRawPathPositivePointCandidateV1
import Theorems.hex_56.hex_7f.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isClosed
import Theorems.hex_3c.hex_e4.Thm_Kyprianou_Ch02_measurableUniversalRightTimeEvaluationV1
import Theorems.hex_09.hex_2e.Thm_strongMarkovJointFiniteTimeAndFuturePathLawV1
import Theorems.hex_57.hex_2a.Thm_positiveClosedHittingTimePrecludesEarlierContactAndAttainsClosedSetV1
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem levyFirstHitDiscountSupermultiplicativeAtNonzeroInputsV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P) (hm : ∀ t, Measurable (X t))
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F) (hFC : F.IsRightContinuous)
    (h0 : ∀ᵐ w ∂P, X 0 w = 0)
    (hr : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) :
    let k (t : WithTop NNReal) := if t = ⊤ then (0:ℝ≥0∞) else
      ENNReal.ofReal (Real.exp (-((t.untopD 0:NNReal):ℝ)))
    let h (a : ℝ) := ∫⁻ w, k (Kyprianou.Ch03.firstHittingTime X {a} w) ∂P
    h x * h y ≤ h (x+y) := by sorry
