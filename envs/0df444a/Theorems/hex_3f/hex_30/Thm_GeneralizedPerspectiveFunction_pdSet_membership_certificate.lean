-- Prove2me | Theorems.hex_3f.hex_30.Thm_GeneralizedPerspectiveFunction_pdSet_membership_certificate
-- name    : GeneralizedPerspectiveFunction.pdSet_membership_certificate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:50.603155+00:00
-- url     : https://prove2.me/theorems/3f307a3d-1fed-56f7-b80f-a3b50288a6fc
-- title:
--   Generalized Perspective Function: pd Set membership certificate
-- statement:
--   Membership in `pdSet` is equivalent to strict positivity.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/BridgeCertificates.lean#L24-L29
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumMechanics/BridgeCertificates.lean#L24-L29

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
set_option autoImplicit true
open GeneralizedPerspectiveFunction
open LownerHeinzTheorem
universe u
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]

theorem GeneralizedPerspectiveFunction.pdSet_membership_certificate (T : (ℋ →L[ℂ] ℋ)) :
    T ∈ pdSet (ℋ := ℋ) ↔ IsStrictlyPositive T := by sorry
