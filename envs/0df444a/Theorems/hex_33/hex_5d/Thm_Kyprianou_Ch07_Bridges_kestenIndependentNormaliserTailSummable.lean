-- Prove2me | Theorems.hex_33.hex_5d.Thm_Kyprianou_Ch07_Bridges_kestenIndependentNormaliserTailSummable
-- name    : Kyprianou.Ch07.Bridges.kestenIndependentNormaliserTailSummable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:39:00.710493+00:00
-- url     : https://prove2.me/theorems/335d8d1a-2e16-5ac8-bcea-e19dc5e1cbc2
-- title:
--   Kesten independent normaliser conditional tail summability
-- statement:
--   Integrate the lower-envelope probability bound over an independent positive-mark sequence. The joint crossing probabilities bound the joint normaliser-exceedance probabilities by a summable multiple. Tonelli then gives almost-sure summability of the conditional tails for each negative path.
-- source:
--   Kesten (1970), Lemma 3, integrated lower-envelope estimate.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.kestenIndependentNormaliserTailSummable {Omega Xi : Type} [MeasurableSpace Omega] [MeasurableSpace Xi]
    (P : Measure Omega) [IsProbabilityMeasure P] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (W : Nat → Xi → Real) (hW : ∀ i, Measurable (W i))
    (a : Nat → Omega → Real) (ha : ∀ n, Measurable (a n)) (haPos : ∀ n w, 0 < a n w)
    (hsmall : ∀ n w x, 0 < n → a n w < x →
      ∃ k : Nat, n ≤ k ∧ (∑ i ∈ Finset.range k,Z i w)/(k:Real) < x/(n:Real))
    (hTail : (∑' n : Nat, (P.prod Q) {z | (∑ i ∈ Finset.range n,Z i z.1) < 4*W n z.2}) < ⊤) :
    ∀ᵐ w ∂P, (∑' n : Nat, Q {v | a n w < W n v}) < ⊤ := by
  sorry
