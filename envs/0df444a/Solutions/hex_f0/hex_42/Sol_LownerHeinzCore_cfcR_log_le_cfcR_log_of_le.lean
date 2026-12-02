-- Prove2me | solution 1 for LownerHeinzCore.cfcR_log_le_cfcR_log_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:03.782814+00:00
-- url     : https://prove2.me/submissions/35ad9476-27ba-4af4-ae71-94b6c0d7119a

import Definitions.hex_c4.hex_ba.Def_Quantum_TraceInequality_LownerHeinz_NegPow
import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Theorems.hex_74.hex_b1.Thm_LownerHeinzCore_log_operatorMonotoneOn_Ioi

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
variable [NonnegSpectrumClass ℝ 𝓐]
namespace LownerHeinzCore
theorem _root_.solution {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ Real.log x) B ≤ cfcR (fun x : ℝ ↦ Real.log x) A :=
  log_operatorMonotoneOn_Ioi hA hB hBA hspA hspB
end LownerHeinzCore
