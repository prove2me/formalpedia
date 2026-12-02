-- Prove2me | Theorems.hex_2f.hex_58.Thm_LownerHeinzCore_Spectral_power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi
-- name    : LownerHeinzCore.Spectral.power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:11.268825+00:00
-- url     : https://prove2.me/theorems/2f584b0c-ec83-5779-90ab-13c6396c7938
-- title:
--   Spectral: power Icc neg one zero neg operator Monotone On Ioi
-- statement:
--   Spectral-order version of
--   `LownerHeinzCore.power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L140-L143
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L140-L143

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_47.hex_c4.Thm_LownerHeinzCore_power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi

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

theorem LownerHeinzCore.Spectral.power_Icc_neg_one_zero_neg_operatorMonotoneOn_Ioi : ∀ p ∈ Set.Icc (-1 : ℝ) 0,
    OperatorMonotoneOn (𝓐 := 𝓐) (Set.Ioi (0 : ℝ)) (fun x ↦ -(x ^ p)) := by sorry
