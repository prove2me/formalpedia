-- Prove2me | Theorems.hex_14.hex_e2.Thm_BPQMLDPC_lemma_27
-- name    : BPQMLDPC.lemma_27
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:22.212657+00:00
-- url     : https://prove2.me/theorems/14e2eaa0-7347-5a58-a787-aebd5d94b17d
-- title:
--   Lemma 27 — $|B|<d_{\min}(C)$ gives full column rank of $H_B$ and unique erasure recovery
-- statement:
--   Let $K$ be a field, $H$ an $m\times N$ matrix over $K$, $C=\ker H$, and $B\subseteq[N]$ with $|B|<d_{\min}(C)$. Then the columns of $H$ indexed by $B$ are linearly independent ($H_B$ has full column rank), and for every $c\in C$ the restriction $c_B$ is the unique solution $x$ of $H_Bx=-H_Gc_G$, $G=[N]\setminus B$.
--
--   Differences from the source:
--   - generalization: C ⊆ F_q^N → any field K; reason: the proof (Appendix C, p. 37) uses only linear algebra over a field; F_q is an instance
--   - encoding: d_min(C) → `dmin` valued in ℕ∞, ⊤ for the zero code; reason: the minimum over an empty set of nonzero codewords; makes |B| < d_min({0}) true, and the conclusion holds there
-- source:
--   A. Mandal, C. Piveteau, J. M. Renes, H. D. Pfister, Quantum Message Passing Convergence and Vanishing Block-Error Probability for Random LDPC Codes, arXiv:2609.05857v2, Lemma 27, p. 26

import Mathlib
import Definitions.hex_55.hex_24.Def_BPQMLDPC_Decoder

namespace BPQMLDPC

open Finset QaryBPQM Filter
open scoped Kronecker Matrix ComplexOrder Topology

/-- arXiv:2609.05857v2, Lemma 27, p. 26 (proof in Appendix C, p. 37): for a linear code `C` with
parity-check matrix `H` and `B ⊆ [N]` with `|B| < d_min(C)`, `H_B` has full column rank; and for a
transmitted codeword `c ∈ C`, `c_B` is the unique solution `x` of `H_B x = −H_G c_G`,
`G = [N] ∖ B`. -/
theorem lemma_27 {K : Type} [Field K] [DecidableEq K] {m N : ℕ} (H : Matrix (Fin m) (Fin N) K)
    (B : Finset (Fin N)) (hB : ((B.card : ℕ) : ℕ∞) < dmin (codeOf H)) :
    LinearIndependent K (fun j : B => fun s => H s j) ∧
      ∀ c ∈ codeOf H, ∀ x : B → K,
        ((fun s => ∑ j : B, H s j * x j) = fun s => -∑ j ∈ Bᶜ, H s j * c j) ↔
          x = fun j : B => c j := by sorry

end BPQMLDPC
