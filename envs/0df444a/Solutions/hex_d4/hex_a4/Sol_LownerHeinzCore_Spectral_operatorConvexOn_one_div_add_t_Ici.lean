-- Prove2me | solution 1 for LownerHeinzCore.Spectral.operatorConvexOn_one_div_add_t_Ici
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:44:08.125881+00:00
-- url     : https://prove2.me/submissions/0f834fb1-fc31-42cc-8644-5e27018642a9

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_e9.hex_9d.Thm_LownerHeinzCore_Spectral_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_3b.hex_4a.Thm_LownerHeinzCore_Spectral_cfcR_one_div_add_le_cfcR_one_div_add_of_le
import Theorems.hex_61.hex_3f.Thm_LownerHeinzCore_cfcR_one_div_add_le_cfcR_one_div_add_of_le
import Theorems.hex_1d.hex_ae.Thm_LownerHeinzCore_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_cd.hex_d0.Thm_LownerHeinzCore_operatorConvexOn_one_div_add_t_Ici

attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_one_div_le_cfcR_one_div_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_one_div_add_le_cfcR_one_div_add_of_le

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33
namespace LownerHeinzCore.Spectral
theorem _root_.solution :
  ∀ t : ℝ, 0 < t →
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 / (x + t)) := by
  intro t ht
  simpa using (LownerHeinzCore.operatorConvexOn_one_div_add_t_Ici (𝓐 := 𝓐) t ht)
end LownerHeinzCore.Spectral
