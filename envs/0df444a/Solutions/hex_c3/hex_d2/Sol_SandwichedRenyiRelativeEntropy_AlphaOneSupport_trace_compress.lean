-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.trace_compress
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:50:42.366198+00:00
-- url     : https://prove2.me/submissions/ff161248-6096-4202-8c64-64689f6dae28

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_cf.hex_aa.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_lift_compress
import Theorems.hex_9b.hex_36.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_trace_lift

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ) :
    Tr (compress σ ρ) = Tr ρ := by
  rw [← trace_lift, lift_compress hρ hsupp]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
