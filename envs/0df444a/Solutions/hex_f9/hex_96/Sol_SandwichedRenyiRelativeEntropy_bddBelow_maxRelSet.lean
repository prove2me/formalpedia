-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.bddBelow_maxRelSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:37:23.486307+00:00
-- url     : https://prove2.me/submissions/934c105a-7335-490f-b8f1-12c26b2c0eb2

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (ρ σ : L ℋ) : BddBelow (maxRelSet ρ σ) :=
  ⟨0, fun _ hx => hx.1⟩
end SandwichedRenyiRelativeEntropy
