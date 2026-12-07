-- Prove2me | Theorems.hex_0a.hex_9d.Thm_IntrinsicCutCost_corollary_5_3
-- name    : IntrinsicCutCost.corollary_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:29.785147+00:00
-- url     : https://prove2.me/theorems/0a9d20f9-a347-5047-ae81-8b2713633cb6
-- title:
--   Corollary 5.3: counterexample to the local-expander corollary of DBT
-- statement:
--   Fix, for every $L\ge1$, a graph on the black vertices of the annulus with the expander properties of Lemma C.1. The codes $G_L$ of Theorem 5.1 and their circuits form a family of two-dimensional 1-local Clifford syndrome-extraction circuits, on square patches of $N_L=(6L+1)^2$ qubits, for a family of local-expander quantum LDPC codes (generator weight at most $132$, qubit incidence at most $36$, local Cheeger constant $h_1\ge1/18$ of the contracted Tanner graph), as in Corollary 1 of Delfosse–Beverland–Tremblay (arXiv:2109.14599v1). Their depth is at most $13$, whereas
--
--   $$
--   \frac{n_L}{\sqrt{N_L}}=\frac{16L^2+8L}{6L+1}\longrightarrow\infty .
--   $$
--
--   Hence there is no $c>0$ with $\operatorname{depth}(C_L)\ge c\,n_L/\sqrt{N_L}$ for all sufficiently large $L$: the conclusion $\operatorname{depth}(C_L)\ge\Omega(n_L/\sqrt{N_L})$ of that corollary does not hold for this family.
--
--   **Formalization Note** The family is indexed by $L+1$, $L\in\mathbb N$; "local-expander" with $\alpha=1/18$, $\varepsilon=1$ is the boundary bound $|\partial A|\ge|A|/18$ for $0<|A|\le n_L/2$.
--
--   Differences from the source:
--   - generalization: the expanders E_m of Lemma C.1 (lexicographically first) → any choice of graphs with the Lemma C.1 properties; reason: the refutation holds for every such choice
--   - reading: the conclusion depth(C_L) ≥ Ω(n_L/√N_L) does not hold for this family → ¬ ∃ c > 0 such that depth(C_L) ≥ c · n_L/√N_L for all sufficiently large L; reason: the negation of the Ω-bound
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Corollary 5.3, eq. (5.4), p. 25; Appendix C.4 (consequences for DBT), pp. 51-52

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit
import Definitions.hex_b3.hex_18.Def_IntrinsicCutCost_Clifford
import Definitions.hex_1f.hex_c2.Def_IntrinsicCutCost_Annulus

namespace IntrinsicCutCost

open Matrix

open Filter in
/-- Corollary 5.3 (arXiv:2609.39705v2, p. 25, eq. (5.4)): counterexample to the local-expander
corollary of DBT (Corollary 1 of arXiv:2109.14599v1).  For any choice of Lemma C.1 expanders, the
codes `G_L` of Theorem 5.1 (indexed by `L + 1`, `L ∈ ℕ`) form a local-expander quantum LDPC family
(weight `≤ 132`, incidence `≤ 36`, local Cheeger constant `h_1 ≥ 1/18`) with two-dimensional
1-local Clifford extraction circuits on square patches of `N_L = (6L + 1)²` qubits in the DBT
model, of depth at most `13`, while `n_L/√N_L = (16L² + 8L)/(6L + 1) → ∞`; hence no bound
`depth(C_L) ≥ c · n_L/√N_L` with `c > 0` holds for all large `L`. -/
theorem corollary_5_3 (E : ∀ L : ℕ, SimpleGraph (AnnBlack (L + 1)))
    (hE : ∀ L, IsC1Expander (E L)) :
    ∃ (pos : ∀ L : ℕ, AnnQ (L + 1) ↪ Fin (6 * (L + 1) + 1) × Fin (6 * (L + 1) + 1))
      (c : ∀ L : ℕ, HwCircuit (gridGraph (6 * (L + 1) + 1) (6 * (L + 1) + 1)) (pos L)
        (Fin (annList (L + 1) (E L)).r → ZMod 2)),
      (∀ L : ℕ, (annList (L + 1) (E L)).WeightLE 132 ∧ (annList (L + 1) (E L)).IncidenceLE 36 ∧
        (∀ A : Finset (AnnQ (L + 1)), 0 < A.card →
          (A.card : ℝ) ≤ (Fintype.card (AnnQ (L + 1)) : ℝ) / 2 →
          (A.card : ℝ) / 18 ≤ edgeBdryCard (annList (L + 1) (E L)).tannerGraph A) ∧
        (c L).IsExact (annList (L + 1) (E L)) ∧ (c L).IsDBTCircuit ∧ (c L).depth ≤ 13 ∧
        (Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ) =
          (16 * ((L : ℝ) + 1) ^ 2 + 8 * (L + 1)) / (6 * (L + 1) + 1)) ∧
      Tendsto (fun L : ℕ => (Fintype.card (AnnQ (L + 1)) : ℝ) /
        Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ)) atTop atTop ∧
      ¬ ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ L in atTop,
        κ * ((Fintype.card (AnnQ (L + 1)) : ℝ) / Real.sqrt ((6 * (L + 1) + 1) ^ 2 : ℝ)) ≤
          ((c L).depth : ℝ) := by sorry

end IntrinsicCutCost
