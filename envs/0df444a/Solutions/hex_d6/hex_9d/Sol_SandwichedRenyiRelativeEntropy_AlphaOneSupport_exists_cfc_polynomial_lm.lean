-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.exists_cfc_polynomial_lm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:53:50.983421+00:00
-- url     : https://prove2.me/submissions/68232617-606c-4629-b795-4bc5aaab13e8

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_b5.hex_c7.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_finite_spectrum_real_lm

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
omit [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {A : L H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    ∃ q : Polynomial ℝ, (∀ r ∈ spectrum ℝ A, q.eval r = f r) ∧
      cfc f A = Polynomial.aeval A q := by
  classical
  let S := (finite_spectrum_real_lm A).toFinset
  let q := Lagrange.interpolate S id f
  have he (r : ℝ) (hr : r ∈ spectrum ℝ A) : q.eval r = f r :=
    Lagrange.eval_interpolate_at_node f Function.injective_id.injOn
      ((finite_spectrum_real_lm A).mem_toFinset.mpr hr)
  refine ⟨q, he, ?_⟩
  calc
    cfc f A = cfc q.eval A := cfc_congr (fun r hr => (he r hr).symm)
    _ = Polynomial.aeval A q := cfc_polynomial q A hA
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
