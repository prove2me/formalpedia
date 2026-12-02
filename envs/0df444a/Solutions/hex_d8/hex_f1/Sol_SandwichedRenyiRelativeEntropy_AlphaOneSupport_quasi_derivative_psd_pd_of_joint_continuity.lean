-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.AlphaOneSupport.quasi_derivative_psd_pd_of_joint_continuity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:52:44.44882+00:00
-- url     : https://prove2.me/submissions/75239e00-6c85-4015-925e-1d2c97f02c4a

import Definitions.hex_5b.hex_e2.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupport
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_c6.hex_78.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneSupportResiduals
import Theorems.hex_ca.hex_6c.Thm_SandwichedRenyiRelativeEntropy_AlphaOneSupport_hasDerivAt_partA_of_joint_continuity
import Theorems.hex_54.hex_32.Thm_CFCTransport_cfc_log_toCLM
import Theorems.hex_fb.hex_7b.Thm_SandwichedRenyiRelativeEntropy_hasDerivAt_partB


set_option autoImplicit true
open QuantumState QuantumChannel GeneralizedPerspectiveFunction MeasureTheory
open scoped ComplexOrder NNReal Topology UniformConvergence
open SandwichedRenyiRelativeEntropy SandwichedRenyiRelativeEntropy.AlphaOneSupport
universe u
variable {H : Type u} [Qudit H] [Nontrivial H]
namespace SandwichedRenyiRelativeEntropy.AlphaOneSupport
theorem _root_.solution {ρ σ : L H} (hρ : 0 ≤ ρ)
    (hσ : σ ∈ pdSetLM)
    (hjoint : ContinuousAt (fun p : ℝ × ℝ =>
      (Tr ((CFC.rpow
        (CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1)) *
          ρ.toContinuousLinearMap *
          CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1))) p.2 *
        CFC.log (CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1)) *
          ρ.toContinuousLinearMap *
          CFC.rpow σ.toContinuousLinearMap ((1 - p.1) / (2 * p.1))) : B H) : L H)).re)
      (1, 1)) :
    HasDerivAt (fun α => (sandwichedQuasi α ρ σ).re)
      (Tr (ρ * (CFC.log ρ - CFC.log σ))).re 1 := by
  have hA := hasDerivAt_partA_of_joint_continuity
    (show 0 ≤ ρ.toContinuousLinearMap from hρ)
    (show σ.toContinuousLinearMap ∈ pdSet from hσ) hjoint
  have hB := hasDerivAt_partB (ρ := ρ.toContinuousLinearMap)
    (show σ.toContinuousLinearMap ∈ pdSet from hσ)
  have ht := hA.add hB
  have hd :
      (Tr ((ρ.toContinuousLinearMap * CFC.log ρ.toContinuousLinearMap : B H) : L H)).re +
        -(Tr ((ρ.toContinuousLinearMap * CFC.log σ.toContinuousLinearMap : B H) : L H)).re =
      (Tr (ρ * (CFC.log ρ - CFC.log σ))).re := by
    rw [← CFCTransport.cfc_log_toCLM ρ, ← CFCTransport.cfc_log_toCLM σ]
    change (Tr (ρ * CFC.log ρ)).re + -(Tr (ρ * CFC.log σ)).re =
      (Tr (ρ * (CFC.log ρ - CFC.log σ))).re
    rw [mul_sub, map_sub, Complex.sub_re, sub_eq_add_neg]
  exact (ht.congr_deriv hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun α => by
    change (sandwichedQuasi α ρ σ).re =
      ((sandwichedQuasi α ρ σ).re -
        (Tr ((ρ.toContinuousLinearMap *
          CFC.rpow σ.toContinuousLinearMap ((1 - α) / α) : B H) : L H)).re) +
        (Tr ((ρ.toContinuousLinearMap *
          CFC.rpow σ.toContinuousLinearMap ((1 - α) / α) : B H) : L H)).re
    exact (sub_add_cancel _ _).symm)
end SandwichedRenyiRelativeEntropy.AlphaOneSupport
