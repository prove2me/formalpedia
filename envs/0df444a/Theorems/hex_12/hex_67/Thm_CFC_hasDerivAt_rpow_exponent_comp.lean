-- Prove2me | Theorems.hex_12.hex_67.Thm_CFC_hasDerivAt_rpow_exponent_comp
-- name    : CFC.hasDerivAt_rpow_exponent_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:22.112514+00:00
-- url     : https://prove2.me/theorems/12678e20-644b-5ae6-bd41-996780c221a1
-- title:
--   CFC: has Deriv At rpow exponent comp
-- statement:
--   **Chain rule** for the fixed-base power in a differentiable exponent `u`:
--       `HasDerivAt (fun α ↦ a ^ u α) (u' • (a ^ u α₀ * log a)) α₀`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L73-L76
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L73-L76

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem CFC.hasDerivAt_rpow_exponent_comp {a : B ℋ} (ha : IsStrictlyPositive a)
    {u : ℝ → ℝ} {u' α₀ : ℝ} (hu : HasDerivAt u u' α₀) :
    HasDerivAt (fun α => CFC.rpow a (u α)) (u' • (CFC.rpow a (u α₀) * CFC.log a)) α₀ := by sorry
