-- Prove2me | solution 1 for LownerHeinzCore.Spectral.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:48:01.420922+00:00
-- url     : https://prove2.me/submissions/cc8d007c-8287-4c6f-a462-38779cf6cd87

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_e9.hex_9d.Thm_LownerHeinzCore_Spectral_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_3b.hex_4a.Thm_LownerHeinzCore_Spectral_cfcR_one_div_add_le_cfcR_one_div_add_of_le
import Theorems.hex_cf.hex_49.Thm_LownerHeinzCore_Spectral_cfcR_ratio_add_le_cfcR_ratio_add_of_le
import Theorems.hex_4f.hex_80.Thm_LownerHeinzCore_Spectral_cfcR_rpow_le_cfcR_rpow_of_le
import Theorems.hex_80.hex_41.Thm_LownerHeinzCore_Spectral_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
import Theorems.hex_a7.hex_f5.Thm_LownerHeinzCore_cfcR_neg_rpow_le_cfcR_neg_rpow_of_le
import Theorems.hex_61.hex_3f.Thm_LownerHeinzCore_cfcR_one_div_add_le_cfcR_one_div_add_of_le
import Theorems.hex_1d.hex_ae.Thm_LownerHeinzCore_cfcR_one_div_le_cfcR_one_div_of_le
import Theorems.hex_b1.hex_c8.Thm_LownerHeinzCore_cfcR_ratio_add_le_cfcR_ratio_add_of_le
import Theorems.hex_66.hex_5c.Thm_LownerHeinzCore_cfcR_rpow_le_cfcR_rpow_of_le
import Theorems.hex_c8.hex_80.Thm_LownerHeinzCore_power_Icc_neg_one_zero_operatorAntitoneOn_Ioi

attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_one_div_le_cfcR_one_div_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_one_div_add_le_cfcR_one_div_add_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_ratio_add_le_cfcR_ratio_add_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_rpow_le_cfcR_rpow_of_le
attribute [local gcongr] LownerHeinzCore.Spectral.cfcR_neg_rpow_le_cfcR_neg_rpow_of_le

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
theorem _root_.solution (p : ℝ)
    (hp : p ∈ Set.Icc (-1 : ℝ) 0) :
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ x ^ p) := by
  simpa using (LownerHeinzCore.power_Icc_neg_one_zero_operatorAntitoneOn_Ioi (𝓐 := 𝓐) p hp)
end LownerHeinzCore.Spectral
