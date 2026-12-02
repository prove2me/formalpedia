-- Prove2me | solution 1 for LownerHeinzCore.Spectral.cfcR_one_div_le_cfcR_one_div_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:42:03.499887+00:00
-- url     : https://prove2.me/submissions/f4eb1733-6eb0-43fc-9da8-4b06ceb68fb2

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_b5.hex_7d.Thm_LownerHeinzCore_Spectral_one_div_operatorAntitoneOn_Ioi
import Theorems.hex_09.hex_c9.Thm_LownerHeinzCore_one_div_operatorAntitoneOn_Ioi


set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
omit [Nontrivial 𝓐]
namespace LownerHeinzCore.Spectral
theorem _root_.solution {A B : 𝓐}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ioi (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ioi (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ 1 / x) A ≤ cfcR (fun x : ℝ ↦ 1 / x) B :=
  one_div_operatorAntitoneOn_Ioi hA hB hBA hspA hspB
end LownerHeinzCore.Spectral
