-- Prove2me | solution 1 for LownerHeinzCore.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:03.273654+00:00
-- url     : https://prove2.me/submissions/bf458e2e-9618-405f-bbcd-c53b517d8552

import Definitions.hex_8e.hex_6b.Def_Quantum_TraceInequality_LownerHeinz_RpowOneTwo
import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Theorems.hex_47.hex_c4.Thm_LownerHeinzCore_power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi
import Theorems.hex_a6.hex_2e.Thm_LownerHeinzCore_operatorAntitoneOn_iff_operatorMonotoneOn_neg


set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
omit [Nontrivial 𝓐]
namespace LownerHeinzCore
theorem _root_.solution (p : ℝ)
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) :
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ p) :=
  (operatorAntitoneOn_iff_operatorMonotoneOn_neg _ _).mpr
    (power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi p hp)
end LownerHeinzCore
