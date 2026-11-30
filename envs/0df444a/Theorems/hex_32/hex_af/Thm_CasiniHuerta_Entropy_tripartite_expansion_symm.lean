-- Prove2me | Theorems.hex_32.hex_af.Thm_CasiniHuerta_Entropy_tripartite_expansion_symm
-- name    : CasiniHuerta.Entropy.tripartite_expansion_symm
-- status  : Proved
-- author  : @naimengye
-- created : 2026-11-25T18:31:31.761296+00:00
-- url     : https://prove2.me/theorems/32af788b-3d2f-42d3-8432-96846c5a4e19
-- title:
--   Eq. (10) — expansion and permutation symmetry of the tripartite information
-- statement:
--   Let $S$ be any real-valued function on the subsets of a set $X$, $I(A,B) = S(A)+S(B)-S(A\cup B)$ the mutual information (1), and
--   $$I(A,B,C) = I(A,B) + I(A,C) - I(A,B\cup C)$$
--   the tripartite information (9). Then for all $A, B, C$
--   $$I(A,B,C) = S(A) + S(B) + S(C) - S(A\cup B) - S(A\cup C) - S(B\cup C) + S(A\cup B\cup C), \qquad (10)$$
--   and consequently $I(A,B,C) = I(B,A,C) = I(A,C,B)$; since these two transpositions generate all permutations, $I(A,B,C)$ has complete permutation symmetry.
--
--   The tripartite information measures the failure of extensivity of the mutual information: a theory is extensive exactly when $I(A,B,C) = 0$, and requirement (f) of Section 5 is this symmetry.
--
--   Differences from the source:
--   - generalization: regions A, B, C (mutual information defined for non intersecting regions), S the entanglement entropy → all subsets A, B, C and every real set function S; reason: (10) and the symmetry are identities of the set-function algebra; the paper's regions and entropy are an instance
-- source:
--   Casini & Huerta, Remarks on the entanglement entropy for disconnected regions, arXiv:0812.1773v2 (JHEP 2009; preprint basis), p. 3 (PDF 3), Eqs. (9)–(10)

import Mathlib
import Definitions.hex_3c.hex_c6.Def_CasiniHuerta_Entropy_mutualInfo

namespace CasiniHuerta.Entropy

/-- arXiv:0812.1773v2, Eqs. (9)–(10), p. 3 (PDF 3). The tripartite information
`I(A, B, C) = I(A, B) + I(A, C) - I(A, B ∪ C)` equals
`S(A) + S(B) + S(C) - S(A ∪ B) - S(A ∪ C) - S(B ∪ C) + S(A ∪ B ∪ C)` (10), and is therefore
invariant under every permutation of `A, B, C` (the two transpositions `A ↔ B`, `B ↔ C`
generate the symmetric group). -/
theorem tripartite_expansion_symm {X : Type*} (S : Set X → ℝ) (A B C : Set X) :
    tripartiteInfo S A B C =
        S A + S B + S C - S (A ∪ B) - S (A ∪ C) - S (B ∪ C) + S (A ∪ B ∪ C) ∧
    tripartiteInfo S A B C = tripartiteInfo S B A C ∧
    tripartiteInfo S A B C = tripartiteInfo S A C B := by sorry

end CasiniHuerta.Entropy
