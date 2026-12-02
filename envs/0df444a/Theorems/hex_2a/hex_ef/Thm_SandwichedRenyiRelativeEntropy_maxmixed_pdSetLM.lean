-- Prove2me | Theorems.hex_2a.hex_ef.Thm_SandwichedRenyiRelativeEntropy_maxmixed_pdSetLM
-- name    : SandwichedRenyiRelativeEntropy.maxmixed_pdSetLM
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:30:50.369737+00:00
-- url     : https://prove2.me/theorems/2aefe5de-15bd-53ab-85b0-56f10bfd51ce
-- title:
--   Sandwiched Renyi Relative Entropy: maxmixed pd Set LM
-- statement:
--   The maximally mixed state on a finite-dimensional Hilbert space is positive definite.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L141-L174
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/PositiveDefiniteLinear.lean#L141-L174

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

theorem SandwichedRenyiRelativeEntropy.maxmixed_pdSetLM (ℋ_env : Type u₅) [Qudit ℋ_env] [Nontrivial ℋ_env] :
    ((Module.finrank ℂ ℋ_env : ℂ)⁻¹ • (1 : L ℋ_env)) ∈ pdSetLM (ℋ := ℋ_env) := by sorry
