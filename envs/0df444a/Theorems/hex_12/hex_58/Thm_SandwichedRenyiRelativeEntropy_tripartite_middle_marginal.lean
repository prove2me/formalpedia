-- Prove2me | Theorems.hex_12.hex_58.Thm_SandwichedRenyiRelativeEntropy_tripartite_middle_marginal
-- name    : SandwichedRenyiRelativeEntropy.tripartite_middle_marginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T03:52:44.059616+00:00
-- url     : https://prove2.me/theorems/12583b12-fca0-5acc-ba97-6f88fdb7a54e
-- title:
--   Sandwiched Renyi Relative Entropy: tripartite middle marginal
-- statement:
--   The two orders of tracing out A and C give the same middle marginal.
--   Source: main.tex:213–215; marginal bookkeeping for Frank–Lieb (2013), Thm. 1.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L61-L103
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/TripartiteSSA.lean#L61-L103

import Definitions.hex_80.hex_d8.Def_Quantum_QuantumEntropy_SandwichedRenyi_NonNeg_Monotonicity
import Definitions.hex_22.hex_9b.Def_Quantum_QuantumEntropy_VonNeumann_SSA
import Definitions.hex_10.hex_98.Def_Quantum_QuantumEntropy_SandwichedRenyi_TripartiteSSA
set_option autoImplicit true
open QuantumState QuantumChannel VonNeumann TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder
open SandwichedRenyiRelativeEntropy
universe u
variable {A B C : Type u} [Qudit A] [Qudit B] [Qudit C]

theorem SandwichedRenyiRelativeEntropy.tripartite_middle_marginal (Z : L (A ⊗[ℂ] (B ⊗[ℂ] C))) :
    QuantumChannel.traceOutLeft (traceOutThird Z) =
      QuantumChannel.traceOutRight (ℋ₂ := B) (ℋ₃ := C)
        (QuantumChannel.traceOutLeft Z) := by sorry
