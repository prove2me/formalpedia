-- Prove2me | Theorems.hex_3e.hex_1e.Thm_RandRegSparse_lemma_C_2
-- name    : RandRegSparse.lemma_C_2
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:38:21.098015+00:00
-- url     : https://prove2.me/theorems/3e1e9319-7de6-5152-91b2-971200127a62
-- title:
--   Lemma C.2 — unmatched vertices of $C_{n,K}[V]$ equal its odd components
-- statement:
--   For all $n,K$ and every $V\subset[n]$: $|V|-2\mu(C_{n,K}[V])=\mathrm{odd}(C_{n,K}[V])$.
--
--   Differences from the source: none.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma C.2, p. 50

import Mathlib
import Definitions.hex_8e.hex_c4.Def_RandRegSparse_KChain
import Definitions.hex_34.hex_4f.Def_TuranMatching_Clique_Setting

namespace RandRegSparse

/-- **Lemma C.2** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Lemma C.2, p. 50). For any `V ⊂ [n]`,
`|V| − 2µ(C_{n,K}[V]) = odd(C_{n,K}[V])`.

**Formalization Note.** Every `n, K` (no condition `2K < n`); `V` any subset of `Fin n`; `µ` is
`TuranMatching.Clique.matchingNumber` of the induced graph; the identity is in `ℤ`. -/
theorem lemma_C_2 (n K : ℕ) (V : Finset (Fin n)) :
    (V.card : ℤ) - 2 * (TuranMatching.Clique.matchingNumber
        ((kChain n K).induce (V : Set (Fin n))) : ℤ) = (oddCount (kChain n K) V : ℤ) := by sorry

end RandRegSparse
