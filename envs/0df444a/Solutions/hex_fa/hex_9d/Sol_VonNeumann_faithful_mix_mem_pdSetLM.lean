-- Prove2me | solution 1 for VonNeumann.faithful_mix_mem_pdSetLM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:52:36.879325+00:00
-- url     : https://prove2.me/submissions/ec1c01ab-3321-436c-a91f-e00a95d07b95

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Theorems.hex_52.hex_77.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_add_nonneg
import Theorems.hex_a2.hex_4c.Thm_SandwichedRenyiRelativeEntropy_pos_smul_one_pdSetLM


set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
namespace VonNeumann
theorem _root_.solution {ρ : L ℋ}
    (hρ : 0 ≤ ρ) {c lam : ℝ} (hc : 0 < c)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1) ∈ pdSetLM := by
  apply pdSetLM_add_nonneg
  · exact smul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hlam1)) hρ
  · exact pos_smul_one_pdSetLM (mul_pos hlam0 hc)
end VonNeumann
