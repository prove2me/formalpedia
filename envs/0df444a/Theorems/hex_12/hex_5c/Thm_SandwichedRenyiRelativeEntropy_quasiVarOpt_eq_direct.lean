-- Prove2me | Theorems.hex_12.hex_5c.Thm_SandwichedRenyiRelativeEntropy_quasiVarOpt_eq_direct
-- name    : SandwichedRenyiRelativeEntropy.quasiVarOpt_eq_direct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:26:49.872258+00:00
-- url     : https://prove2.me/theorems/125caefe-83a6-55df-9454-59b9fa9d3b82
-- title:
--   Sandwiched Renyi Relative Entropy: quasi Var Opt eq direct
-- statement:
--   The Sandwiched Renyi Relative Entropy construction uses the quasi Var Opt eq direct property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L69-L75
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/DefinitionCore.lean#L69-L75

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
open LiebAndoTrace GeneralizedPerspectiveFunction
universe uDef
variable {ℋ : Type uDef} [Qudit ℋ]

theorem SandwichedRenyiRelativeEntropy.quasiVarOpt_eq_direct (α : ℝ) (ρ σ : L ℋ) :
    quasiVarOpt α ρ σ =
      CFC.rpow σ ((1 - α) / (2 * α)) *
        CFC.rpow (CFC.rpow σ ((1 - α) / (2 * α)) * ρ *
          CFC.rpow σ ((1 - α) / (2 * α))) (α - 1) *
        CFC.rpow σ ((1 - α) / (2 * α)) := by sorry
