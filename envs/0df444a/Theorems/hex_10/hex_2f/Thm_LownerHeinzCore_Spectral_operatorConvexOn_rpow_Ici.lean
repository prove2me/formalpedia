-- Prove2me | Theorems.hex_10.hex_2f.Thm_LownerHeinzCore_Spectral_operatorConvexOn_rpow_Ici
-- name    : LownerHeinzCore.Spectral.operatorConvexOn_rpow_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:44:02.975187+00:00
-- url     : https://prove2.me/theorems/102f431b-f1b2-52fb-aa59-a4e59159fb72
-- title:
--   Spectral: operator Convex On rpow Ici
-- statement:
--   Spectral-order version of `LownerHeinzCore.operatorConvexOn_rpow_Ici`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L132-L135
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L132-L135

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_97.hex_6b.Thm_LownerHeinzCore_operatorConvexOn_rpow_Ici

set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
open LownerHeinzCore.Spectral
variable {𝓐 : Type u} [CStarAlgebra 𝓐]
variable [Nontrivial 𝓐]
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_32
attribute [local instance] LownerHeinzCore.Spectral._p2m_local_instance_b079a0bd44_33

theorem LownerHeinzCore.Spectral.operatorConvexOn_rpow_Ici : ∀ p ∈ Set.Icc (1 : ℝ) 2,
    OperatorConvexOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x ↦ x ^ p) := by sorry
