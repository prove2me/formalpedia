-- Prove2me | Theorems.hex_05.hex_39.Thm_IDPDilation_nfold_line_convexity
-- name    : IDPDilation.nfold_line_convexity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:29:48.884334+00:00
-- url     : https://prove2.me/theorems/05393c95-1d35-505c-9d85-5cd5dff371ce
-- title:
--   Corollary 12 + Proposition 7 of [Lig26]: $n$-fold IP value functions are convex extensible along every line with period $2^{O((r+s)\Delta)^{r(r+s)}}$
-- statement:
--   There is an absolute constant $c$ such that for all $r,s,\Delta\in\mathbb Z_{\ge0}$ there is a positive integer
--
--   $$M\le2^{\left(c\,(\max(r,1)+s)\,\Delta\right)^{\max(r,1)\,(\max(r,1)+s)}}$$
--
--   with the following property. For every $n$-fold matrix $A\in\mathbb Z^{m\times n}$ with $r$ global rows, $s$ local rows per block and coefficients bounded by $\Delta$ in absolute value (any number of blocks, any block widths), every separable convex $f:\mathbb R^n\to\mathbb R\cup\{\infty\}$, every offset $b\in\mathbb Z^m$ and every line $L\subseteq\mathbb R^m$, the value function
--
--   $$h(z)=\inf\{f(x): Ax=b+Mz,\ x\in\mathbb Z^n\}$$
--
--   is convex extensible on $L\cap\mathbb Z^m$.
--
--   This is the periodic convexity along one-dimensional subspaces that the proof of Theorem 20 of [Lig26] feeds into the framework of Lemma 18 to solve 4-block IPs with a single global variable.
--
--   **Formalization Note** The $n$-fold class is `FourBlockIP.FPT.nfold r s Δ`. $h$ is `FourBlockIP.FPT.valueFn` (an `EReal` infimum) and convex extensibility is `ConvexExtensibleOnExt`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 37, proof of Theorem 20: 'Corollary 12 and Proposition 7 together show that (12) is convex extensible on a 1-dimensional subspace for M = 2^{O((r+s)∆)^{r(r+s)}}'. Corollary 12 is FourBlockIP.FPT.lemma_5 (mission source Lemma 5); Proposition 7 on p. 7.

import Mathlib
import Definitions.hex_3d.hex_83.Def_FourBlockIP_FPT_Polyhedra
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

namespace IDPDilation

open FourBlockIP.FPT

theorem nfold_line_convexity : ∃ c : ℕ, ∀ r s delta : ℕ, ∃ M : ℕ,
    0 < M ∧ M ≤ 2 ^ ((c * (max r 1 + s) * delta) ^ (max r 1 * (max r 1 + s))) ∧
    ∀ m n (A : Matrix (Fin m) (Fin n) ℤ), (⟨m, n, A⟩ : SizedMatrix) ∈ nfold r s delta →
      ∀ (f : SepConvexExt n) (b : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ)),
        Module.finrank ℝ L.direction = 1 →
        ConvexExtensibleOnExt (valueFn A f b M) {z | castVec z ∈ L} := by sorry

end IDPDilation
