-- Prove2me | Theorems.hex_1b.hex_7a.Thm_CFC_hasDerivAt_rpow_exponent
-- name    : CFC.hasDerivAt_rpow_exponent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:37:06.226791+00:00
-- url     : https://prove2.me/theorems/1b7a618a-921a-5aab-9c32-c45f4632b7eb
-- title:
--   CFC: has Deriv At rpow exponent
-- statement:
--   **Fixed-base exponent derivative.** For a strictly positive `a : ℋ →L[ℂ] ℋ`, the
--       operator power `s ↦ a ^ s` is differentiable in the exponent with
--       `HasDerivAt (fun s ↦ a ^ s) (a ^ s₀ * log a) s₀`.
--
--   Source: arXiv:1306.3142v4, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L66-L69
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L66-L69

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
set_option autoImplicit true
open CFC
open QuantumState
open scoped Topology
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem CFC.hasDerivAt_rpow_exponent {a : B ℋ} (ha : IsStrictlyPositive a) (s₀ : ℝ) :
    HasDerivAt (fun s => CFC.rpow a s) (CFC.rpow a s₀ * CFC.log a) s₀ := by sorry
