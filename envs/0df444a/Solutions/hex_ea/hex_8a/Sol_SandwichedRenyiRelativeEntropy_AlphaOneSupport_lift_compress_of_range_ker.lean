-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.lift_compress_of_range_ker
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:49:37.902822+00:00
-- url     : https://prove2.me/submissions/bd9502b3-8804-40d8-ad20-1149bb7eba63

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_7a.hex_99.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_apply_starProjection

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A σ : L H}
    (hrange : ∀ x, A x ∈ supportSpace σ) (hker : SupportLE A σ) :
    lift σ (compress σ A) = A := by
  ext x
  change (supportSpace σ).starProjection
    (A ((supportSpace σ).starProjection x)) = A x
  rw [(supportSpace σ).starProjection_eq_self_iff.mpr (hrange _)]
  exact apply_starProjection hker x
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
