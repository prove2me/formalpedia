-- Prove2me | Theorems.hex_25.hex_bf.Thm_EPRPhase_claim_5_lemma_9
-- name    : EPRPhase.claim_5_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:22.870921+00:00
-- url     : https://prove2.me/theorems/25bf7e78-8484-5673-a471-8f3179c6fc4c
-- title:
--   Claim 5 (proof of Lemma 9) — $|C_{j,k}|=\binom Lj\binom{L-1}{k-j}$
-- statement:
--   Let $L\ge2$, $0\le k\le L-1$, $0\le j\le L-1$, and let $C_{j,k}$ be the set of $k$-subsets of the vertices of $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) with exactly $j$ left vertices. Claim 5. There are $\binom Lj\binom{L-1}{k-j}$ vertices in $C_{j,k}$ (for $j>k$ the binomial with negative lower index is $0$).
--
--   Differences from the source:
--   - encoding: C(L−1, k−j) with k − j < 0 read as 0 → explicit case split `if j ≤ k then C(L,j)·C(L−1,k−j) else 0` (Nat.choose); reason: ℕ subtraction would make k − j = 0 for j > k; same instances
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 5 (proof of Lemma 9, Appendix C.3), p. 35

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 5 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.3, p. 35). There are
`C(L, j)·C(L − 1, k − j)` vertices in `C_{j,k}`.

**Formalization Note** `C_{j,k} = partC L k j` is the set of `k`-subsets of the vertices of
`K_{L,L−1}` (left side `Fin L`, right side `Fin (L − 1)`) with exactly `j` left vertices; the range is
the paper's `0 ≤ k ≤ L − 1`, `0 ≤ j ≤ L − 1` ("there are `L` parts corresponding to `0 ≤ j ≤ L − 1`",
p. 35), with `L ≥ 2` (C.3.2). `C(·,·)` is `Nat.choose`; for `j > k` the binomial `C(L − 1, k − j)` with
a negative lower index is `0`, written as the explicit case split. -/
theorem claim_5_lemma_9 (L k j : ℕ) (hL : 2 ≤ L) (hk : k ≤ L - 1) (hj : j ≤ L - 1) :
    (partC L k j).card = if j ≤ k then L.choose j * (L - 1).choose (k - j) else 0 := by sorry

end EPRPhase
