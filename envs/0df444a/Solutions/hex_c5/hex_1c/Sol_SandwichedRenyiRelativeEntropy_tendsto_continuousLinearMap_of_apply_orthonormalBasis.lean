-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.tendsto_continuousLinearMap_of_apply_orthonormalBasis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:38:56.711837+00:00
-- url     : https://prove2.me/submissions/4a49b928-ad17-4340-8997-26a58cfed32f

import Definitions.hex_3a.hex_0a.Def_Quantum_QuantumEntropy_Common_TraceNonnegativeLinear
import Definitions.hex_94.hex_3b.Def_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_1a.hex_9b.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Approximation
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge
import Definitions.hex_8f.hex_b1.Def_Quantum_QuantumMechanics_Channel_Basic
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_21.hex_fd.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_ContinuityCore
import Theorems.hex_4b.hex_77.Thm_QuantumChannel_continuousLinearMap_eq_sum_outer_product
import Theorems.hex_0c.hex_29.Thm_QuantumChannel_continuous_outerL


set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open scoped ComplexOrder NNReal Topology
universe u
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ℋ)
    {X : Type*} {l : Filter X}
    (T : X → B ℋ)
    (T₀ : B ℋ)
    (hT : ∀ i,
      Filter.Tendsto
        (fun x => T x (b i))
        l
        (nhds (T₀ (b i)))) :
    Filter.Tendsto T l (nhds T₀) := by
  rw [QuantumChannel.continuousLinearMap_eq_sum_outer_product b T₀]
  have hfun : T = fun x => ∑ i : ι,
      (outer_product (b i) (T x (b i))).toContinuousLinearMap :=
    funext fun x => QuantumChannel.continuousLinearMap_eq_sum_outer_product b (T x)
  rw [hfun]
  apply tendsto_finset_sum
  intro i _
  exact ((QuantumChannel.continuous_outerL (b i)).tendsto _).comp (hT i)
end SandwichedRenyiRelativeEntropy
