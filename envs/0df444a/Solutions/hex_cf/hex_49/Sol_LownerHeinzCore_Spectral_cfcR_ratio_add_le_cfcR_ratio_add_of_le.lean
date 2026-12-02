-- Prove2me | solution 1 for LownerHeinzCore.Spectral.cfcR_ratio_add_le_cfcR_ratio_add_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:43.188203+00:00
-- url     : https://prove2.me/submissions/a882644d-4886-4db3-b759-26b7f4746672

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_a1.hex_16.Thm_LownerHeinzCore_Spectral_ratio_add_t_operatorMonotoneOn_Ici
import Theorems.hex_7a.hex_11.Thm_LownerHeinzCore_ratio_add_t_operatorMonotoneOn_Ici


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
theorem _root_.solution {t : ℝ} (ht : 0 < t)
    {A B : 𝓐} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (hBA : B ≤ A)
    (hspA : spectrum ℝ A ⊆ Set.Ici (0 : ℝ))
    (hspB : spectrum ℝ B ⊆ Set.Ici (0 : ℝ)) :
    cfcR (fun x : ℝ ↦ x / (x + t)) B ≤ cfcR (fun x : ℝ ↦ x / (x + t)) A :=
  ratio_add_t_operatorMonotoneOn_Ici t ht hA hB hBA hspA hspB
end LownerHeinzCore.Spectral
