-- Prove2me | Theorems.hex_3d.hex_7b.Thm_Kyprianou_Ch07_Bridges_iidFiniteRatioCrossingProbabilitySummable
-- name    : Kyprianou.Ch07.Bridges.iidFiniteRatioCrossingProbabilitySummable
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:05:35.861292+00:00
-- url     : https://prove2.me/theorems/3d7bdec6-fc66-50d4-8ff1-d937038cc03d
-- title:
--   Finite IID positive ratio test implies summable large positive crossing probabilities
-- statement:
--   The upper renewal truncated-mean estimate bounds U(x/c) by (2/c) x/m(x) when 0<c≤1. The finite ratio integral and the signed next-mark renewal identity give summability of the large positive crossing probabilities.
-- source:
--   Erickson (1973), Corollary 4 and Lemma 3.

import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.iidFiniteRatioCrossingProbabilitySummable {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (hNeg : 0<P {w | X 0 w < 0})
    (c : Real) (hc : 0 < c) (hc1 : c ≤ 1)
    (hD : let F := P.map (X 0)
      let G := P.map (fun w => max 0 (-X 0 w))
      (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x /
        (∫⁻ z, ENNReal.ofReal (min z x) ∂G) ∂F) < ⊤) :
    (∑' n, P {w | 0 < X n w ∧
      (∑ k ∈ Finset.range n,max 0 (-X k w)) ≤ X n w/c}) < ⊤ := by
  sorry
