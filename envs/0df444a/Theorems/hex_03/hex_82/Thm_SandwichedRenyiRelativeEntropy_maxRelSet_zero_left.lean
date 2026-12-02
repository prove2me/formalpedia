-- Prove2me | Theorems.hex_03.hex_82.Thm_SandwichedRenyiRelativeEntropy_maxRelSet_zero_left
-- name    : SandwichedRenyiRelativeEntropy.maxRelSet_zero_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:37:13.200218+00:00
-- url     : https://prove2.me/theorems/03827059-db58-5ad1-a199-ef5fe03d5580
-- title:
--   Sandwiched Renyi Relative Entropy: max Rel Set zero left
-- statement:
--   For nonneg `τ`, `maxRelSet 0 τ = [0, ∞)`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L108-L114
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/MaxRelativeEntropy/Defs.lean#L108-L114

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.maxRelSet_zero_left {ℋ' : Type u} [Qudit ℋ'] [Nontrivial ℋ']
    {τ : L ℋ'} (hτ : 0 ≤ τ) :
    maxRelSet (0 : L ℋ') τ = Set.Ici (0 : ℝ) := by sorry
