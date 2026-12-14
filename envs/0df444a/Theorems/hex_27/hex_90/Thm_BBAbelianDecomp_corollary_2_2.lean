-- Prove2me | Theorems.hex_27.hex_90.Thm_BBAbelianDecomp_corollary_2_2
-- name    : BBAbelianDecomp.corollary_2_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:07.485341+00:00
-- url     : https://prove2.me/theorems/2790ad0a-225d-5628-b78f-5586b2479bb0
-- title:
--   Corollary 2.2 — $r(G)+j$ uniform elements generate $G$ with probability $>1-2^{-(j-1)}$
-- statement:
--   Let $G$ be a finite Abelian group with minimal number of generators $r=r(G)$, and let $j\ge1$. Choose $q=r+j$ elements of $G$ independently and uniformly at random, and let $P_j$ be the probability that they generate $G$. Then
--   $$P_j>1-2^{-(j-1)},\qquad\text{equivalently}\qquad 1-P_j<2^{-(j-1)}=O(2^{-j}).$$
--
--   This is the random-generation estimate behind every generation event in the algorithm: of the candidate list, of the auxiliary elements $a_j$, of the dual samples in Lemma 4.3, and of the character rows.
--
--   **Formalization Note** $P_j$ is the number of generating $q$-tuples divided by $|G|^q$.
--
--   Differences from the source:
--   - encoding: 1 − P_j < 2^{−(j−1)} = O(2^{−j}) → the inequality 1 − P_j < 2^{−(j−1)}; the clause = O(2^{−j}) is the identity 2^{−(j−1)} = 2·2^{−j} and is not restated; reason: the O-clause carries no further content
-- source:
--   Luo, Li, Le Gall, Improved Quantum Algorithms for Black-Box Abelian Group Decomposition, arXiv:2609.36480v2, Corollary 2.2, p. 9 (PDF 9)

import Mathlib
import Definitions.hex_b5.hex_f7.Def_BBAbelianDecomp_Basic

namespace BBAbelianDecomp

open Classical in
/-- arXiv:2609.36480v2, Corollary 2.2, p. 9 (PDF 9). If `q = r + j` elements (`r = r(G)`, `j ≥ 1`) are
chosen independently and uniformly from a finite Abelian group `G`, the probability `P_j` that they
generate `G` satisfies `P_j > 1 − 2^{−(j−1)}`, i.e. `1 − P_j < 2^{−(j−1)}`. -/
theorem corollary_2_2 (G : Type*) [AddCommGroup G] [Fintype G] (j : ℕ) (hj : 1 ≤ j) :
    let q := minGens G + j
    let Pj : ℝ := ((Finset.univ.filter fun g : Fin q → G =>
        AddSubgroup.closure (Set.range g) = ⊤).card : ℝ) / (Fintype.card G : ℝ) ^ q
    1 - (2 : ℝ) ^ (-((j : ℤ) - 1)) < Pj ∧ 1 - Pj < (2 : ℝ) ^ (-((j : ℤ) - 1)) := by sorry

end BBAbelianDecomp
