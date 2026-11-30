-- Prove2me | Theorems.hex_08.hex_6e.Thm_QuantumOnePCA369_PauliPCA_orth_projection_compression_opnorm
-- name    : QuantumOnePCA369.PauliPCA.orth_projection_compression_opnorm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:11:55.212335+00:00
-- url     : https://prove2.me/theorems/086e6f66-26ee-5b26-a91c-b469187cc19e
-- title:
--   Projection compressions: $\|\Pi A\Pi\|_\infty\le\|A\|_\infty$
-- statement:
--   Let $\Pi$ be an orthogonal projection on $\mathbb C^N$, i.e. an $N\times N$ complex matrix with $\Pi^\dagger=\Pi$ and $\Pi^2=\Pi$, and let $A$ be any $N\times N$ complex matrix. In the operator norm $\|\cdot\|_\infty$:
--
--   1. $\|\Pi\|_\infty\le1$;
--   2. $\|I-\Pi\|_\infty\le1$;
--   3. $\|\Pi A\Pi\|_\infty\le\|A\|_\infty$;
--   4. $\|(I-\Pi)A(I-\Pi)\|_\infty\le\|A\|_\infty$;
--   5. $\|(I-\Pi)A\|_\infty\le\|A\|_\infty$.
--
--   Orthogonal projections are contractions, so compressing a matrix by one does not increase its norm. The proof of Lemma 4.1 uses item 3 in the chain $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$. The proof of Lemma 4.2 uses items 4–5 for the compressions $(I-\Pi)\nu(I-\Pi)$ and $(I-\Pi)\nu$ by the projection onto the discarded eigenspace.
--
--   **Formalization Note** The norm is Mathlib's $L^2$ operator norm on matrices (`Matrix.Norms.L2Operator`). The projection is given by `P.IsHermitian` and `P * P = P`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Section 4: proof of Lemma 4.1 (p. 13), "by rank-1 interlacing, $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$", and proof of Lemma 4.2 (p. 14), the bounds on $\|(I-\Pi)\nu\|_\infty$ and $\|(I-\Pi)\nu(I-\Pi)\|_\infty$, where compressing by an orthogonal projection does not increase the operator norm.

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem orth_projection_compression_opnorm :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (P A : Matrix n n ℂ), P.IsHermitian → P * P = P → ‖P‖ ≤ 1 ∧ ‖1 - P‖ ≤ 1 ∧ ‖P * A * P‖ ≤ ‖A‖ ∧ ‖(1 - P) * A * (1 - P)‖ ≤ ‖A‖ ∧ ‖(1 - P) * A‖ ≤ ‖A‖ := by sorry

end QuantumOnePCA369.PauliPCA
