-- Prove2me | solution 2 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.mem_spectrum_real_lm_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:37.153549+00:00
-- url     : https://prove2.me/submissions/8f1db61e-3e8d-4331-9cb2-12dd9dd4f331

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
theorem solution {A : L H} {r : ℝ} :
    r ∈ spectrum ℝ A ↔ (r : ℂ) ∈ spectrum ℂ A := by 
  exact Iff.rfl
