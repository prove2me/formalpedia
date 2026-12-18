-- Prove2me | Theorems.hex_3b.hex_00.Thm_QNICNoGo_fact_4_2
-- name    : QNICNoGo.fact_4_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:43:55.973784+00:00
-- url     : https://prove2.me/theorems/3b008bd1-e5b9-595a-9499-537b0bb7172e
-- title:
--   Fact 4.2: $\{1_A\otimes B: B\in CP(B,C)\}$ is downward-closed
-- statement:
--   The set $\mathcal M=\{1_A\otimes B: B\in CP(B,C)\}$ of completely positive maps $L(A\otimes B)\to L(A\otimes C)$ acting trivially on $A$ is downward-closed in the completely positive order: if $Z$ is completely positive and $Z\le1_A\otimes B$ with $B$ completely positive, then $Z=1_A\otimes B'$ for a completely positive $B'$.
--
--   Differences from the source: none.
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, Fact 4.2, p. 14

import Definitions.hex_99.hex_19.Def_QNICNoGo_Supermap

set_option autoImplicit false

open scoped Matrix ComplexOrder

namespace QNICNoGo

/-- **Fact 4.2** (p. 14). `M = {1_A ⊗ B : B ∈ CP(B, C)} ⊂ CP(AB, AC)` is downward-closed. -/
theorem fact_4_2 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype c] [DecidableEq c] :
    DownClosed (idTensorCPSet a b c) := by sorry

end QNICNoGo
