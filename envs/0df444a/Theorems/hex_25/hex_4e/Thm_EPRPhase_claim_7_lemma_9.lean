-- Prove2me | Theorems.hex_25.hex_4e.Thm_EPRPhase_claim_7_lemma_9
-- name    : EPRPhase.claim_7_lemma_9
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:24.810606+00:00
-- url     : https://prove2.me/theorems/254e6fa8-531d-54bb-84cf-9cc95c524a96
-- title:
--   Claim 7 (proof of Lemma 9) — the top eigenvector of $M_{k,L}$ lies in $W_k$
-- statement:
--   Standing data of Appendix C.3: a real $a\ge4$, an integer $L\ge2$, the complete bipartite graph $K_{L,L-1}$ (left side of $L$, right side of $L-1$ vertices) and $M_{k,L}=aD(T_k(K_{L,L-1}))+A(T_k(K_{L,L-1}))$; $\lambda_1\ge\lambda_2\ge\cdots$ are eigenvalues with multiplicity. $W_k$ is the span of the indicator vectors of the parts $C_{j,k}$, $0\le j\le k$. Claim 7. For any $1\le k\le L-1$, the unique maximum eigenvector of $M_{k,L}$ is in $W_k$: every eigenvector of $M_{k,L}$ for its largest eigenvalue lies in $W_k$.
--
--   Differences from the source:
--   - generalization: a > 4 (C.3.2, the gadget term aXX − YY − ZZ) → a ≥ 4; reason: C.3.4–C.3.5 work "for any a ≥ 4"; the statement for a ≥ 4 specializes to a > 4
--   - reading: "the unique maximum eigenvector" → every eigenvector for the largest eigenvalue; reason: uniqueness up to scaling is Claim 4; the span W_k is scale-invariant
-- source:
--   Marwaha, Sud, A complexity phase transition at the EPR Hamiltonian, arXiv:2604.13026v1, Claim 7 (proof of Lemma 9, Appendix C.3), p. 37

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase

/-- Claim 7 (arXiv:2604.13026v1, proof of Lemma 9, Appendix C.3.3, p. 37). For any
`1 ≤ k ≤ L − 1`, the unique maximum eigenvector of `M_{k,L}` is in `W_k`.

**Formalization Note** Standing data of Appendix C.3 (pp. 34–41): the real `a ≥ 4` (C.3.4–C.3.5
"for any `a ≥ 4`"; C.3.2 builds the gadget for `a > 4`) and the integer `L ≥ 2`. `K_{L,L−1}` has left
side `Fin L` and right side `Fin (L − 1)`; `T_k` is the token graph of Definition 3 (p. 34);
`M_{k,L} = Mmat a L k = a·D + A`. `eigDesc A i` is the `(i+1)`-th largest eigenvalue of `A` with
multiplicity (roots of the characteristic polynomial in decreasing order), so `λ₁ = eigDesc A 0`,
`λ₂ = eigDesc A 1`. `W_k = Wspan L k` is spanned by the indicator vectors of the parts
`C_{j,k}`, `0 ≤ j ≤ k` (the paper's `c_{j,k}` are these normalized; the span is the same). "The
unique maximum eigenvector" is read through Claim 4 (the top eigenspace is one-dimensional): every
eigenvector of `M_{k,L}` for its largest eigenvalue lies in `W_k`. -/
theorem claim_7_lemma_9 (a : ℝ) (ha : 4 ≤ a) (L k : ℕ) (hL : 2 ≤ L) (hk1 : 1 ≤ k)
    (hk2 : k ≤ L - 1) (v : TokV L k → ℝ)
    (hv : Mmat a L k *ᵥ v = eigDesc (Mmat a L k) 0 • v) :
    v ∈ Wspan L k := by sorry

end EPRPhase
