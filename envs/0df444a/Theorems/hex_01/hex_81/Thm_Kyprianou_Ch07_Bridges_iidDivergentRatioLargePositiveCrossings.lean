-- Prove2me | Theorems.hex_01.hex_81.Thm_Kyprianou_Ch07_Bridges_iidDivergentRatioLargePositiveCrossings
-- name    : Kyprianou.Ch07.Bridges.iidDivergentRatioLargePositiveCrossings
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:06:36.071509+00:00
-- url     : https://prove2.me/theorems/018142f3-2459-5934-8c8a-d7a489c63412
-- title:
--   Divergent IID mark ratio test forces infinitely many large positive crossings with positive probability
-- statement:
--   Construct the renewal process of negative-part marks. Its positive truncated mean is finite and nondecreasing at every positive argument. The renewal lower estimate and the divergent ratio test force a divergent half-level crossing integral. The signed next-mark pair law identifies this integral with the sum of the crossing probabilities. The IID lag bound, quadratic block estimate and dependent Borel–Cantelli theorem give a positive lower bound for the probability of infinitely many crossings.
-- source:
--   Erickson (1973), Corollary 4 and Lemmas 2–3.

import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch05
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.iidDivergentRatioLargePositiveCrossings {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : Nat → Omega → Real) (hm : ∀ n, Measurable (X n))
    (hi : iIndepFun X P) (hId : ∀ n, P.map (X n)=P.map (X 0))
    (hNeg : 0<P {w | X 0 w < 0})
    (hD : let F := P.map (X 0)
      let G := P.map (fun w => max 0 (-X 0 w))
      (∫⁻ x in Ioi (0:Real), ENNReal.ofReal x /
        (∫⁻ z, ENNReal.ofReal (min z x) ∂G) ∂F)=⊤) :
    (1/4:ENNReal)/5 ≤ P {w | ∀ N : Nat, ∃ n≥N, 0<X n w ∧
      (∑ k ∈ Finset.range n,max 0 (-X k w))≤X n w/2} := by
  sorry
