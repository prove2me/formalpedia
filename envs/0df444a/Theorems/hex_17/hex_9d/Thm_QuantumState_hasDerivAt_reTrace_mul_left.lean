-- Prove2me | Theorems.hex_17.hex_9d.Thm_QuantumState_hasDerivAt_reTrace_mul_left
-- name    : QuantumState.hasDerivAt_reTrace_mul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:53:30.576032+00:00
-- url     : https://prove2.me/theorems/179d17ea-e500-5c1b-b507-287ca3bd1e94
-- title:
--   Quantum State: has Deriv At re Trace mul left
-- statement:
--   A derivative of an `(ℋ →L[ℂ] ℋ)`-valued path pushes through `X ↦ Re Tr (ρ * X)`
--       (a continuous real-linear functional in finite dimension).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L109-L117
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/CFCDeriv.lean#L109-L117

import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
set_option autoImplicit true
open QuantumState
universe v
variable {ℋ : Type v} [Qudit ℋ]

theorem QuantumState.hasDerivAt_reTrace_mul_left {F : ℝ → B ℋ} {F' : B ℋ}
    {α₀ : ℝ} (ρ : B ℋ)
    (hF : HasDerivAt F F' α₀) :
    HasDerivAt (fun α =>
      (Tr ((ρ * F α : B ℋ) : L ℋ)).re)
      ((Tr ((ρ * F' : B ℋ) : L ℋ)).re) α₀ := by sorry
