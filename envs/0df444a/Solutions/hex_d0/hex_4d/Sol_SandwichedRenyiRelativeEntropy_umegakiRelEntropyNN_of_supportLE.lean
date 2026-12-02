-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.umegakiRelEntropyNN_of_supportLE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:59:14.16716+00:00
-- url     : https://prove2.me/submissions/b74ed191-65d7-4478-a64f-98c4850d6923

import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_42.hex_dd.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneCore

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L ℋ} (h : SupportLE ρ σ) :
    umegakiRelEntropyNN ρ σ = (umegakiNorm ρ σ : EReal) := by
  unfold umegakiRelEntropyNN
  rw [if_pos h]
end SandwichedRenyiRelativeEntropy
