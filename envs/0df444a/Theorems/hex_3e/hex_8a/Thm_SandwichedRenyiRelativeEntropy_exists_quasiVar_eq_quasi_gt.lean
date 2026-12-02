-- Prove2me | Theorems.hex_3e.hex_8a.Thm_SandwichedRenyiRelativeEntropy_exists_quasiVar_eq_quasi_gt
-- name    : SandwichedRenyiRelativeEntropy.exists_quasiVar_eq_quasi_gt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:26:51.621927+00:00
-- url     : https://prove2.me/theorems/3e8a3e21-41f5-52a2-90d7-328289952d28
-- title:
--   Sandwiched Renyi Relative Entropy: exists quasi Var eq quasi gt
-- statement:
--   Attainment for `α > 1`, as the direct corollary of the explicit optimizer.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L295-L300
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L295-L300

import Definitions.hex_d8.hex_cc.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteSet
import Definitions.hex_5f.hex_b4.Def_Quantum_QuantumEntropy_YoungInequalityLinear
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u
variable {ℋ : Type u} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.exists_quasiVar_eq_quasi_gt {α : ℝ} (hα : 1 < α) {ρ σ : L ℋ}
    (hρ : ρ.IsPositive) (hσ : σ.IsPositive)
    (hσ_unit : IsUnit σ) :
    ∃ H : L ℋ, H.IsPositive ∧ quasiVar α ρ σ H = sandwichedQuasi α ρ σ := by sorry
