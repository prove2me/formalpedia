-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.maxRelSet_subset_of_cptp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:37:23.999714+00:00
-- url     : https://prove2.me/submissions/b08f3544-3cf7-4ed5-a751-f424cfe38bb8

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs

set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {𝒦 : Type u} [Qudit 𝒦] [Nontrivial 𝒦]
    (Φ : CPTP ℋ 𝒦)
    {ρ σ : L ℋ} :
    maxRelSet ρ σ ⊆ maxRelSet
      (Φ.toFun ρ)
      (Φ.toFun σ) := by
  intro lam hlam
  refine ⟨hlam.1, ?_⟩
  have h1 := map_nonneg Φ.toCompletelyPositiveMap (sub_nonneg.mpr hlam.2)
  rw [map_sub, map_smul] at h1
  exact sub_nonneg.mp h1
end SandwichedRenyiRelativeEntropy
