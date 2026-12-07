-- Prove2me | Theorems.hex_23.hex_58.Thm_IntrinsicCutCost_theorem_5_1
-- name    : IntrinsicCutCost.theorem_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:23.273416+00:00
-- url     : https://prove2.me/theorems/2358ea8b-efb4-5605-baa7-35bc79e32ace
-- title:
--   Theorem 5.1: expanding presentations with constant-depth extraction
-- statement:
--   For every integer $L\ge1$ and every graph $E$ on the $m=4L(L+1)$ black vertices with the expander properties of Lemma C.1, the square-annulus surface code with the white vertex check $A_{w_0}$ removed is a CSS stabilizer code with parameters $[[n_L,1,L+1]]$, $n_L=16L^2+8L$, and the recombined list $G_L(E)$ is an independent generating list of the same signed stabilizer group, with:
--
--   1. every generator of weight at most $132$ and every qubit in the support of at most $36$ generators;
--   2. at least $|A|/18$ edges of the contracted Tanner graph of $G_L(E)$ leaving every nonempty set $A$ of at most $n_L/2$ qubits;
--   3. on the $(6L+1)\times(6L+1)$ square grid, with each data qubit at a fixed site and two-qubit gates only between nearest neighbours, a Clifford circuit of quantum depth at most $13$ implementing the exact Lüders instrument of $G_L(E)$; it prepares ancillas in $|0\rangle$ or $|+\rangle$ and returns them to these states, never measures a data qubit individually, and reports each syndrome bit of $G_L(E)$ as a parity of measurement outcomes, as in the model of Sections 2.1-2.2 of Delfosse–Beverland–Tremblay (arXiv:2109.14599v1).
--
--   Expansion of a chosen check list therefore does not force extraction depth: the intrinsic cut cost of the annulus code stays $O(L)$ across a line.
--
--   **Formalization Note** "Independent generating list of its stabilizer group" is stated as: independent, same binary space and same code projector as the original list (a signed group without $-I$ is determined by its code space).
--
--   Differences from the source:
--   - generalization: E_m the lexicographically first graph of the search in Lemma C.1 → any graph E on the black vertices with maximum degree ≤ 32 and |N(S)| ≥ |S|/4 for 0 < |S| ≤ m/2; reason: the proof uses only these properties, which E_m has; the paper notes that any such family serves
--   - encoding: returns ancillas to |0⟩/|+⟩, no individual data measurement, syndrome bits as parities of outcomes → the DBT-model predicate of the Clifford module (factorization of every trajectory output, single-outcome one-qubit primitives at data sites, F_2-linear report of the outcome bits); reason: the model of [DBT21, Sections 2.1-2.2] as the paper uses it
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Theorem 5.1, p. 24; Appendix C.2-C.3, eqs. (C.6)-(C.8), pp. 49-51

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford
import Definitions.hex_1f.hex_c2.Def_IntrinsicCutCost_Annulus

namespace IntrinsicCutCost

open Matrix

/-- Theorem 5.1 (arXiv:2609.39705v2, p. 24; Appendix C.2-C.3): for every `L ≥ 1` and every graph
`E` on the black vertices with the properties of Lemma C.1, the square-annulus code with the white
vertex check `A_{w₀}` removed is a CSS stabilizer code `[[n_L, 1, L+1]]`, `n_L = 16L² + 8L`, and
the recombined list `G_L(E)` is an independent generating list of the same signed stabilizer
group with
1. weight at most `132` and qubit incidence at most `36`;
2. at least `|A|/18` contracted-Tanner-graph edges leaving every nonempty set `A` of at most
   `n_L/2` qubits;
3. a nearest-neighbour Clifford circuit on the `(6L+1) × (6L+1)` grid, data at fixed sites, of
   quantum depth at most `13` implementing the exact Lüders instrument of `G_L(E)`, which
   prepares ancillas in `|0⟩` or `|+⟩` and returns them to these states, never measures a data
   qubit individually, and reports each syndrome bit as a parity of measurement outcomes. -/
theorem theorem_5_1 (L : ℕ) (hL : 1 ≤ L) (E : SimpleGraph (AnnBlack L)) (hE : IsC1Expander E) :
    Fintype.card (AnnQ L) = 16 * L ^ 2 + 8 * L ∧
    (annOrig L).Commuting ∧ (annOrig L).Indep ∧ (annOrig L).IsCSS ∧ (annOrig L).k = 1 ∧
    (annOrig L).distance = (L + 1 : ℕ) ∧
    (annList L E).Commuting ∧ (annList L E).Indep ∧ (annList L E).IsCSS ∧
    (annList L E).space = (annOrig L).space ∧ (annList L E).proj 0 = (annOrig L).proj 0 ∧
    (annList L E).WeightLE 132 ∧ (annList L E).IncidenceLE 36 ∧
    (∀ A : Finset (AnnQ L), 0 < A.card → (A.card : ℝ) ≤ (Fintype.card (AnnQ L) : ℝ) / 2 →
      (A.card : ℝ) / 18 ≤ edgeBdryCard (annList L E).tannerGraph A) ∧
    ∃ (pos : AnnQ L ↪ Fin (6 * L + 1) × Fin (6 * L + 1))
      (c : HwCircuit (gridGraph (6 * L + 1) (6 * L + 1)) pos (Fin (annList L E).r → ZMod 2)),
      c.IsExact (annList L E) ∧ c.IsDBTCircuit ∧ c.depth ≤ 13 := by sorry

end IntrinsicCutCost
