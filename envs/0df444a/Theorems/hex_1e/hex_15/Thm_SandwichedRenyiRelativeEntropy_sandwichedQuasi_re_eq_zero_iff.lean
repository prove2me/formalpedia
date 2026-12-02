-- Prove2me | Theorems.hex_1e.hex_15.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_re_eq_zero_iff
-- name    : SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_eq_zero_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:38:44.106074+00:00
-- url     : https://prove2.me/theorems/1e15709c-9da0-5046-a874-ae0f3cd572bb
-- title:
--   Sandwiched Renyi Relative Entropy: sandwiched Quasi re eq zero iff
-- statement:
--   **Zero criterion for the sandwiched quasi-entropy.** For `0 < α` and `ρ ≥ 0`,
--       the real part of the quasi-entropy vanishes iff the conjugated operator does:
--       `Q_α(ρ‖σ).re = 0 ↔ σ^β ρ σ^β = 0`, where `β = (1−α)/(2α)`.
--
--   Source: arXiv:1306.5358v3, chapter-level reference (no numbered correspondence).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L625-L652
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/NonNeg/ContinuityCore.lean#L625-L652

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.sandwichedQuasi_re_eq_zero_iff
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {α : ℝ} (hα0 : 0 < α) {ρ σ : L ℋ} (hρ : 0 ≤ ρ) :
    (sandwichedQuasi α ρ σ).re = 0 ↔
      CFC.rpow σ ((1 - α) / (2 * α)) * ρ * CFC.rpow σ ((1 - α) / (2 * α)) = 0 := by sorry
