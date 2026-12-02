-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.compression_invariance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:56:56.432059+00:00
-- url     : https://prove2.me/submissions/df4dd565-6200-4910-ac47-b85bd573d753

import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Definitions.hex_5a.hex_ee.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportCompression
import Theorems.hex_46.hex_d5.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_rpow
import Theorems.hex_72.hex_e6.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_umegaki_product
import Theorems.hex_10.hex_52.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_compress_sandwich
import Theorems.hex_7e.hex_d7.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_rpow_apply_eq_zero_of_mem_ker
import Theorems.hex_e3.hex_ca.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_sandwich_support
import Theorems.hex_c3.hex_d2.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_trace_compress
import Theorems.hex_9b.hex_36.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_trace_lift
import Theorems.hex_a3.hex_0c.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_umegaki_product_eq_lift_compress


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
attribute [local instance] subspaceQudit
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} [Nontrivial (supportSpace σ)]
    (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (hsupp : SupportLE ρ σ) :
    Tr (compress σ ρ) = Tr ρ ∧
    (∀ α : ℝ, 0 < α →
      sandwichedQuasi α (compress σ ρ) (compress σ σ) = sandwichedQuasi α ρ σ) ∧
    ρ * (CFC.log ρ - CFC.log σ) =
      lift σ (compress σ ρ * (CFC.log (compress σ ρ) - CFC.log (compress σ σ))) ∧
    umegakiNorm (compress σ ρ) (compress σ σ) = umegakiNorm ρ σ := by
  have hprod := umegaki_product_eq_lift_compress hρ hσ hsupp
  rw [compress_umegaki_product hρ hσ hsupp] at hprod
  refine ⟨trace_compress hρ hsupp, ?_, hprod, ?_⟩
  · intro α hα
    let t := (1 - α) / (2 * α)
    let K := CFC.rpow σ t * ρ * CFC.rpow σ t
    have hK : 0 ≤ K := conjugate_nonneg_of_nonneg hρ CFC.rpow_nonneg
    have hKs : SupportLE K σ := sandwich_support hσ hsupp t
    have hpower : SupportLE (CFC.rpow K α) σ := by
      intro x hx
      exact rpow_apply_eq_zero_of_mem_ker hK (hKs hx) (ne_of_gt hα)
    change Tr (CFC.rpow
      (CFC.rpow (compress σ σ) t * compress σ ρ * CFC.rpow (compress σ σ) t) α) =
      Tr (CFC.rpow K α)
    rw [← compress_sandwich hρ hσ hsupp, ← compress_rpow hK hKs]
    exact trace_compress CFC.rpow_nonneg hpower
  · unfold umegakiNorm
    rw [trace_compress hρ hsupp, hprod, trace_lift]
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
