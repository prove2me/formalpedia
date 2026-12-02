-- Prove2me | Theorems.hex_2c.hex_8e.Thm_SandwichedRenyiRelativeEntropy_trace_rpow_sub_eq_integral
-- name    : SandwichedRenyiRelativeEntropy.trace_rpow_sub_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:03.908735+00:00
-- url     : https://prove2.me/theorems/2c8ed3e8-451a-570c-b8e2-530ab9aa2f05
-- title:
--   Sandwiched Renyi Relative Entropy: trace rpow sub eq integral
-- statement:
--   **FTC step.** For a strictly positive `K`, `Re Tr(K^α − K^1)` is the integral of
--       `s ↦ Re Tr(K^s · log K)` over `[1, α]` (operator FTC + pushing `Re ∘ Tr` through).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L237-L263
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L237-L263

import Definitions.hex_de.hex_0a.Def_Quantum_QuantumEntropy_SandwichedRenyiNonNeg
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_47.hex_6c.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneDefinitions
import Definitions.hex_e5.hex_4e.Def_Quantum_QuantumMechanics_BridgeCertificates
import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.trace_rpow_sub_eq_integral {K : B ℋ} (hK : IsStrictlyPositive K) (α : ℝ) :
    (Tr ((CFC.rpow K α - CFC.rpow K 1 : B ℋ) : L ℋ)).re =
      ∫ s in (1:ℝ)..α,
        (Tr ((CFC.rpow K s * CFC.log K : B ℋ) : L ℋ)).re := by sorry
