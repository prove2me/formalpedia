-- Prove2me | Theorems.hex_2b.hex_6c.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_trace_rpow_fixed
-- name    : SandwichedRenyiRelativeEntropy.hasDerivAt_trace_rpow_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:45:24.438124+00:00
-- url     : https://prove2.me/theorems/2b6cd403-d4c9-5322-9951-f8849ef74c15
-- title:
--   Sandwiched Renyi Relative Entropy: has Deriv At trace rpow fixed
-- statement:
--   **Fixed-base FTC building block.** For a strictly positive `K`, `s ↦ Re Tr(K^s)`
--       has derivative `Re Tr(K^s · log K)` (cornerstone + `hasDerivAt_reTrace_mul_left`).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L183-L188
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/Umegaki/AlphaOneLinear.lean#L183-L188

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

theorem SandwichedRenyiRelativeEntropy.hasDerivAt_trace_rpow_fixed {K : B ℋ} (hK : IsStrictlyPositive K) (s₀ : ℝ) :
    HasDerivAt (fun s =>
      (Tr ((CFC.rpow K s : B ℋ) : L ℋ)).re)
      ((Tr ((CFC.rpow K s₀ * CFC.log K : B ℋ) : L ℋ)).re) s₀ := by sorry
