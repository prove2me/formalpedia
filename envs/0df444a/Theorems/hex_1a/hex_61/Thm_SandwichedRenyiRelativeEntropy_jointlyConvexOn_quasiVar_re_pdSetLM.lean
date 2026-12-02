-- Prove2me | Theorems.hex_1a.hex_61.Thm_SandwichedRenyiRelativeEntropy_jointlyConvexOn_quasiVar_re_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.jointlyConvexOn_quasiVar_re_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:29:24.225862+00:00
-- url     : https://prove2.me/theorems/1a61c788-df0d-59fa-9109-a7cff807f550
-- title:
--   Sandwiched Renyi Relative Entropy: jointly Convex On quasi Var re pd Set LM
-- statement:
--   The Sandwiched Renyi Relative Entropy construction uses the jointly Convex On quasi Var re pd Set LM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L451-L458
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/JointConvexityLinear.lean#L451-L458

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open LiebAndoTrace GeneralizedPerspectiveFunction
open scoped MatrixOrder
universe u₃
variable {ℋ : Type u₃} [Qudit ℋ]
variable [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.jointlyConvexOn_quasiVar_re_pdSetLM {α : ℝ} (hα : 1 < α)
    {H : L ℋ} (hH : H ∈ pdSetLM (ℋ := ℋ)) :
    JointlyConvexOn (pdSetLM (ℋ := ℋ)) (pdSetLM (ℋ := ℋ))
      (fun ρ σ => (quasiVar α
        (ρ : L ℋ)
        (σ : L ℋ)
        (H : L ℋ)).re) := by sorry
