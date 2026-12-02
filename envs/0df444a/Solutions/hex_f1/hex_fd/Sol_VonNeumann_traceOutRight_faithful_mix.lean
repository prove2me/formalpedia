-- Prove2me | solution 1 for VonNeumann.traceOutRight_faithful_mix
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T03:53:59.46619+00:00
-- url     : https://prove2.me/submissions/10d70d37-cd61-46c8-8aee-4c1354560ac8

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_85.hex_b4.Def_Quantum_QuantumEntropy_VonNeumann_StateTensor
import Definitions.hex_56.hex_f5.Def_Quantum_QuantumEntropy_VonNeumann_PartialTraceThirdCPTP
import Definitions.hex_7e.hex_79.Def_Quantum_QuantumEntropy_UmegakiDPI_NonNegLift
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Theorems.hex_b3.hex_8a.Thm_VonNeumann_traceOutRight_map


set_option autoImplicit true
open VonNeumann
open QuantumState QuantumChannel TensorProduct
open GeneralizedPerspectiveFunction SandwichedRenyiRelativeEntropy
open scoped ComplexOrder Topology
universe u
variable {ℋ₁ ℋ₂ : Type u} [Qudit ℋ₁] [Qudit ℋ₂]
namespace VonNeumann
theorem _root_.solution
    (ρ : L (ℋ₁ ⊗[ℂ] ℋ₂)) (c lam : ℝ) :
    QuantumChannel.traceOutRight
        (((1 - lam : ℝ) : ℂ) • ρ + ((lam * c : ℝ) : ℂ) • 1) =
      ((1 - lam : ℝ) : ℂ) • QuantumChannel.traceOutRight ρ +
        ((lam * (c * (Module.finrank ℂ ℋ₂ : ℝ)) : ℝ) : ℂ) • 1 := by
  rw [map_add, map_smul, map_smul, ← TensorProduct.map_one,
    traceOutRight_map, LinearMap.trace_one, smul_smul]
  congr 1
  push_cast
  ring_nf
end VonNeumann
