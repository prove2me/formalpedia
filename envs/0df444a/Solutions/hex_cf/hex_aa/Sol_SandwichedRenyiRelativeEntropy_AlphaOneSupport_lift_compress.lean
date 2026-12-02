-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.lift_compress
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:49:37.018383+00:00
-- url     : https://prove2.me/submissions/15265d14-661f-4604-871c-f562eee1431e

import Definitions.hex_e9.hex_28.Def_Quantum_QuantumEntropy_SandwichedRenyi_Umegaki_AlphaOneLinear
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Theorems.hex_88.hex_0a.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_coe_compress_apply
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
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ) (hsupp : SupportLE ρ σ) :
    lift σ (compress σ ρ) = ρ := by
  ext x
  change (compress σ ρ ((supportSpace σ).orthogonalProjection x) : H) = ρ x
  rw [coe_compress_apply hρ hsupp]
  exact apply_starProjection hsupp x
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
