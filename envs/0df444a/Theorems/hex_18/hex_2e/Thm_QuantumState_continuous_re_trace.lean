-- Prove2me | Theorems.hex_18.hex_2e.Thm_QuantumState_continuous_re_trace
-- name    : QuantumState.continuous_re_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:21.291483+00:00
-- url     : https://prove2.me/theorems/182e3875-017a-53d6-ace2-95e9ad80f1dc
-- title:
--   Quantum State: continuous re trace
-- statement:
--   `X ↦ Re Tr X` is continuous on `ℋ →L[ℂ] ℋ` (finite dimension), with the
--       trace evaluated after the canonical passage to linear endomorphisms.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L128-L132
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L128-L132

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
set_option autoImplicit true
open QuantumState
universe v
variable {ℋ : Type v} [Qudit ℋ]

theorem QuantumState.continuous_re_trace :
    Continuous (fun X : B ℋ =>
      (Tr (X : L ℋ)).re) := by sorry
