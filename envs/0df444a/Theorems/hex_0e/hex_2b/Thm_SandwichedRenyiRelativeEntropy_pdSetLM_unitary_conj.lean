-- Prove2me | Theorems.hex_0e.hex_2b.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_unitary_conj
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_unitary_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:30:50.492918+00:00
-- url     : https://prove2.me/theorems/0e2b19a3-4135-539a-afeb-34abe5bf4ee0
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM unitary conj
-- statement:
--   Unitary conjugation preserves `pdSetLM`.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L178-L187
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L178-L187

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Definitions.hex_7e.hex_7a.Def_Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.pdSetLM_unitary_conj {A : L ℋ} (hA : A ∈ pdSetLM (ℋ := ℋ))
    (V : unitary (L ℋ)) :
    (V : L ℋ) * A * star (V : L ℋ) ∈ pdSetLM (ℋ := ℋ) := by sorry
