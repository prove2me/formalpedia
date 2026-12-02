-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sInf_maxRelSet_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:37:58.578067+00:00
-- url     : https://prove2.me/submissions/4e60149f-9abb-46b1-a496-32d749d52239

import Definitions.hex_ed.hex_b0.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Defs
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_c8.hex_a6.Def_Quantum_QuantumEntropy_SandwichedRenyi_MaxRelativeEntropy_Defs
import Theorems.hex_cc.hex_7c.Thm_SandwichedRenyiRelativeEntropy_maxRelSet_pos_lowerBound
import Theorems.hex_6d.hex_38.Thm_SandwichedRenyiRelativeEntropy_nonneg_le_smul_of_suppLE


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {ρ σ : L ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ)
    (hρ0 : ρ ≠ 0)
    (hsupp : SupportLE ρ σ) :
    0 < sInf (maxRelSet ρ σ) := by
  obtain ⟨c, hc_pos, hc_lb⟩ := maxRelSet_pos_lowerBound hρ hσ hρ0 hsupp
  obtain ⟨lam, hlam_pos, hlam_le⟩ := nonneg_le_smul_of_suppLE hρ hσ hsupp
  have hne : (maxRelSet ρ σ).Nonempty := ⟨lam, hlam_pos.le, hlam_le⟩
  exact lt_of_lt_of_le hc_pos (le_csInf hne hc_lb)
end SandwichedRenyiRelativeEntropy
