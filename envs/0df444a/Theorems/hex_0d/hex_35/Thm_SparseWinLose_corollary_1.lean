-- Prove2me | Theorems.hex_0d.hex_35.Thm_SparseWinLose_corollary_1
-- name    : SparseWinLose.corollary_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:50:31.965469+00:00
-- url     : https://prove2.me/theorems/0d355caa-bca4-5879-8f78-8e2ee62528b4
-- title:
--   Corollary 1: finding an inverse-polynomial $\varepsilon$-NE of a 3-sparse win–lose bimatrix game is PPAD-hard
-- statement:
--   There is a constant $c$ such that, for 3-sparse $\{0,1\}$-valued (win–lose) $n\times m$ bimatrix games and $N=\max(n,m)$, finding an $N^{-c}$-approximate Nash equilibrium is PPAD-hard: every problem of PPAD reduces to it by a polynomial-time search reduction.
--
--   Differences from the source:
--   - reading: "ε ∈ O(1/poly(n))" → $\exists c\in\mathbb N$ with $\varepsilon=1/N^c$; reason: "it is PPAD-hard to find a O(1/n^17)-WSNE" (PDF 22) and the abstract's "inverse-polynomial ε"; a smaller $\varepsilon$ only shrinks the answer set
--   - encoding: the size $n$ of a zero-one bimatrix game → $N=\max(n,m)$ for an $n\times m$ game, $n,m\ge1$; reason: instances are rectangular (the simulations change the shape); $n+m$ would be polynomially equivalent
--   - encoding: games and equilibria over the reals; PPAD-hardness undefined in the paper → rational games and answers coded by the published encRatMatrix / encRatVec / encRatRect; PPAD-hardness is CEPolytopeHard.PPADHard (every PPAD problem reduces by a polynomial-time search reduction); reason: Lean convention for search problems on bit strings; rational games have rational equilibria, so no instance changes
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Corollary 1, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_5d.hex_08.Def_CEPolytopeHard_PPADHard
import Definitions.hex_ec.hex_24.Def_SparseWinLose_SearchProblems

set_option autoImplicit false

namespace SparseWinLose

/-- **Corollary 1** (arXiv:2602.18380v2, Corollary 1, p. 20 (PDF 22)): "It is PPAD-hard to find an
ε-NE for ε ∈ O(1/poly(n)) for a zero-one bimatrix game that is 3-sparse."

There is a constant `c` such that finding an `N^{-c}`-approximate Nash equilibrium of a 3-sparse
`{0, 1}`-valued (win–lose) `n × m` bimatrix game, `N = max n m`, is PPAD-hard: every PPAD problem
reduces to `SparseWinLoseNE c` by a polynomial-time search reduction.

**Formalization Note** "ε ∈ O(1/poly(n))" is read as `∃ c`, `ε = N^{-c}`, with `N = max n m`, as in
Theorem 6. The paper derives it from Theorem 6 and Lemma 1 ([8, Lemma 3.2]: an `(ε²/8)`-NE of a
`[0,1]`-valued game yields an ε-WSNE in polynomial time); both are proof obligations, not premises.
PPAD-hardness is the published `CEPolytopeHard.PPADHard`. -/
theorem corollary_1 : ∃ c : ℕ, CEPolytopeHard.PPADHard (SparseWinLoseNE c) := by sorry

end SparseWinLose
