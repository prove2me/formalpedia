-- Prove2me | Theorems.hex_05.hex_1a.Thm_LownerHeinzCore_Spectral_one_div_add_t_operatorAntitoneOn_Ici
-- name    : LownerHeinzCore.Spectral.one_div_add_t_operatorAntitoneOn_Ici
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:41:54.70118+00:00
-- url     : https://prove2.me/theorems/051ad168-91c7-5b7c-8ba1-e8b1e64fcb30
-- title:
--   Spectral: one div add t operator Antitone On Ici
-- statement:
--   Spectral-order version of `LownerHeinzCore.one_div_add_t_operatorAntitoneOn_Ici`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L60-L64
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/TraceInequality/LownerHeinz/Spectral.lean#L60-L64

import Definitions.hex_5b.hex_27.Def_Quantum_TraceInequality_LownerHeinz_Log
import Definitions.hex_f9.hex_f9.Def_Quantum_TraceInequality_LownerHeinz_Spectral
import Theorems.hex_3c.hex_13.Thm_LownerHeinzCore_one_div_add_t_operatorAntitoneOn_Ici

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

theorem LownerHeinzCore.Spectral.one_div_add_t_operatorAntitoneOn_Ici :
  ∀ t : ℝ, 0 < t →
    OperatorAntitoneOn (𝓐 := 𝓐) (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ 1 / (x + t)) := by sorry
