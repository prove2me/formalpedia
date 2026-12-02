-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.sandwich_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:51:06.89446+00:00
-- url     : https://prove2.me/submissions/ef77f0e9-6dca-40a3-8285-3237dfb39803

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_7e.hex_d7.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_rpow_apply_eq_zero_of_mem_ker

set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ)
    (t : ℝ) : SupportLE (CFC.rpow σ t * ρ * CFC.rpow σ t) σ := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · intro x hx
    change CFC.rpow σ t (ρ (CFC.rpow σ t x)) = 0
    rw [rpow_apply_eq_zero_of_mem_ker hσ hx (ne_of_lt ht), map_zero, map_zero]
  · rw [ht, show CFC.rpow σ 0 = 1 from CFC.rpow_zero σ hσ, one_mul, mul_one]
    exact hsupp
  · intro x hx
    change CFC.rpow σ t (ρ (CFC.rpow σ t x)) = 0
    rw [rpow_apply_eq_zero_of_mem_ker hσ hx (ne_of_gt ht), map_zero, map_zero]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
