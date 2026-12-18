-- Prove2me | Theorems.hex_3c.hex_d6.Thm_IntrinsicCutCost_theorem_3_5
-- name    : IntrinsicCutCost.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:20.357492+00:00
-- url     : https://prove2.me/theorems/3cd6ee73-63ce-5a8c-a81d-38d1d379b8a0
-- title:
--   Theorem 3.5: adaptive extraction across a cut, $\chi_{Q\cap L}(S)\le 2g_L(\beta)$ and $\operatorname{depth}(C)\ge\kappa(S,G_{hw})/2$
-- statement:
--   Let $S$ be the binary space of a stabilizer code with independent commuting signed generators, let $G_{hw}$ be a finite hardware graph with data sites $Q$, and let $C$ be an exact adaptive hardware-local extraction circuit (Definition 2.2). Then:
--
--   1. for every hardware region $L$ and every nonzero complete Kraus trajectory $\beta$,
--   $$
--   \chi_{Q\cap L}(S)\le 2g_L(\beta),
--   $$
--   where $g_L(\beta)$ is the number of two-qubit operations of $\beta$ on edges of $\partial L$ (gates, measurements and channels alike);
--   2. consequently
--   $$
--   \operatorname{depth}(C)\ge\tfrac12\,\kappa(S,G_{hw}),\qquad\kappa(S,G_{hw})=\max_{L:|\partial L|>0}\frac{\chi_{Q\cap L}(S)}{|\partial L|};
--   $$
--   3. if a region has no boundary edge, then $\chi_{Q\cap L}(S)=0$: a cut with empty boundary and positive intrinsic cost admits no exact extraction circuit.
--
--   The bound assumes no code distance, rate, correctability or Clifford structure, allows intermediate measurements and arbitrary classical adaptation, and holds for every circuit on every finite hardware graph.
--
--   **Formalization Note** Every vertex holds one qubit (a vertex without a qubit in the paper is an idle ancilla here, which can always be prepared there); mixed product ancillas are finite decompositions; $\kappa$ is a supremum over the finitely many regions with nonempty boundary and equals $0$ when there are none. The third clause is the contrapositive form of "exact extraction is impossible".
--
--   Differences from the source:
--   - encoding: at most one qubit at each vertex → exactly one qubit (data or ancilla) at each vertex; reason: an empty vertex can host an idle ancilla that a circuit may prepare at will; the two circuit classes implement the same instruments with the same layers
--   - encoding: if a cut has no boundary edge but positive χ, exact extraction is impossible → for an exact circuit, every region with empty boundary has χ_{Q∩L}(S) = 0; reason: contrapositive of the same statement
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Theorem 3.5, eqs. (3.5)-(3.7), p. 16; Appendix A.3, eqs. (A.16)-(A.20), pp. 36-37

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit

namespace IntrinsicCutCost

open Matrix

/-- Theorem 3.5 (arXiv:2609.39705v2, p. 16, eqs. (3.6)-(3.7)): every exact adaptive
hardware-local extraction circuit (Definition 2.2) for a stabilizer code satisfies, for every
hardware region `L` and every nonzero complete Kraus trajectory `β`,
`χ_{Q∩L}(S) ≤ 2 g_L(β)`; consequently `depth(C) ≥ κ(S, G_hw)/2`; and a region with no boundary
edge has `χ_{Q∩L}(S) = 0` (a positive cost with empty boundary admits no exact circuit). -/
theorem theorem_3_5 {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
    (G : SimpleGraph V) (pos : D ↪ V) (C : PauliList D) (hC : C.Commuting) (hI : C.Indep)
    (c : HwCircuit G pos (Fin C.r → ZMod 2)) (hex : c.IsExact C) :
    (∀ (L : Finset V) (β : c.FTraj), c.K β ≠ 0 →
        chi C.space (dataIn pos L : Set D) ≤ 2 * c.cross L β) ∧
    kappa G pos C.space / 2 ≤ (c.depth : ℝ) ∧
    ∀ L : Finset V, edgeBoundary G L = ∅ → chi C.space (dataIn pos L : Set D) = 0 := by sorry

end IntrinsicCutCost
