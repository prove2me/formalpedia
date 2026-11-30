-- Prove2me | Theorems.hex_01.hex_02.Thm_Kyprianou_Ch07_Bridges_iidConsecutiveBlockSums
-- name    : Kyprianou.Ch07.Bridges.iidConsecutiveBlockSums
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:29:40.960864+00:00
-- url     : https://prove2.me/theorems/01026e19-302a-5cd4-bbb4-8947717b5d52
-- title:
--   Consecutive fixed-length blocks of IID real increments are IID
-- statement:
--   Group the joint product law into consecutive blocks by measurable currying, then sum each block; the total is the original partial sum.
-- source:
--   Kesten (1970), Lemma 3, dyadic blocking argument.

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.iidConsecutiveBlockSums {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun Z P) (hId : ∀ i, P.map (Z i) = P.map (Z 0))
    (k : Nat) (hk : 0 < k) :
    let B := fun j w => ∑ i ∈ Finset.range k, Z (j*k+i) w
    (∀ j, Measurable (B j)) ∧ iIndepFun B P ∧
      (∀ j, P.map (B j) = P.map (B 0)) ∧
      (∀ m w, ∑ j ∈ Finset.range m, B j w = ∑ i ∈ Finset.range (m*k), Z i w) := by
  sorry
