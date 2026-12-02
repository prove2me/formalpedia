-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.sandwichedRenyiDiv_unitary_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:31:02.53177+00:00
-- url     : https://prove2.me/submissions/da91fb11-a1ca-4f59-81a2-7d61b60d910d

import Definitions.hex_bf.hex_e8.Def_Quantum_QuantumEntropy_SandwichedRenyi_DefinitionCore
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_87.hex_fb.Def_Quantum_TraceInequality_LiebAndo_LinearMapsCore
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Theorems.hex_5c.hex_47.Thm_SandwichedRenyiRelativeEntropy_trace_unitary_conj
import Theorems.hex_7e.hex_a2.Thm_SandwichedRenyiRelativeEntropy_sandwichedQuasi_unitary_conj

set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
universe u₄
variable {ℋ : Type u₄} [Qudit ℋ]
open scoped NNReal
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution (α : ℝ) (ρ σ : L ℋ) (U : unitary (L ℋ)) :
    sandwichedRenyiDiv α ((U : L ℋ) * ρ * (star U : L ℋ))
        ((U : L ℋ) * σ * (star U : L ℋ)) =
      sandwichedRenyiDiv α ρ σ := by
  unfold sandwichedRenyiDiv
  rw [sandwichedQuasi_unitary_conj, trace_unitary_conj]
end SandwichedRenyiRelativeEntropy
