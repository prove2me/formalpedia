-- Prove2me | Theorems.hex_32.hex_22.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_strictPositivity_certificate
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_strictPositivity_certificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:42:09.177162+00:00
-- url     : https://prove2.me/theorems/3222bd40-4c6f-5991-b744-539b8692d91d
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM strict Positivity certificate
-- statement:
--   Membership in `pdSetLM` is equivalent to strict positivity.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L50-L54
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/Common/PositiveDefiniteCertificates.lean#L50-L54

import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_d9.hex_ad.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteCertificates
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.pdSetLM_strictPositivity_certificate (A : L ℋ) :
    A ∈ pdSetLM (ℋ := ℋ) ↔ IsStrictlyPositive A := by sorry
