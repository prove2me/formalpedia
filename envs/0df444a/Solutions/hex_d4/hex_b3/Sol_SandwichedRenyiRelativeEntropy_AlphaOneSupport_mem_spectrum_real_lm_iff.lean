-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.mem_spectrum_real_lm_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:52:22.059052+00:00
-- url     : https://prove2.me/submissions/87d1708d-9700-485d-a5a0-1930bde18944

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A : L H} {r : ℝ} :
    r ∈ spectrum ℝ A ↔ (r : ℂ) ∈ spectrum ℂ A := by
  letI : IsScalarTower ℝ ℂ (L H) :=
    ⟨fun r c x => by
      change ((r : ℂ) * c) • x = (r : ℂ) • c • x
      rw [mul_smul]⟩
  rw [← spectrum.preimage_algebraMap ℂ (R := ℝ)]
  rfl
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
