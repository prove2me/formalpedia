-- Prove2me | solution 3 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.mem_spectrum_real_lm_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:54:17.341813+00:00
-- url     : https://prove2.me/submissions/0b309ec3-1be7-4302-9ff9-f05b7f618031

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold spectrum; first | tauto | simp_all | grind | aesop)
