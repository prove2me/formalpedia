-- Prove2me | Theorems.hex_3e.hex_5e.Thm_AgnosticTNS_Aux_P374_approx_top_subspace_bound
-- name    : AgnosticTNS.Aux.P374.approx_top_subspace_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:48:00.239324+00:00
-- url     : https://prove2.me/theorems/3e5e4922-1839-5a5a-97ee-7acfad48ce4f
-- title:
--   Discarded part under approximate diagonalisation, (3.74) (Proposition 3.10)
-- statement:
--   This is Equation (3.74) in the proof of Proposition 3.10 of Caro–McHugh–Strelchuk (computational cost of the agnostic learner): retaining the top eigenvectors of an *approximate diagonalisation* of the tomography estimate still bounds the discarded part of the true state, without any eigenvalue gap.
--
--   Let $\sigma\ge0$ be a subnormalised state on $\mathbb C^{\alpha}$, $\operatorname{Tr}\sigma\le1$, let $\hat\sigma$ be an estimate with $\|\sigma-\hat\sigma\|_\infty\le\gamma/2$ (subnormalised tomography to accuracy $\gamma/2$), and let $H$ be a matrix with $\|H-\hat\sigma\|_\infty\le\nu$ (the output of approximate diagonalisation, (3.73)). Let $\Lambda\ge1$, let $W$ be the span of $\min\{\Lambda,|\alpha|\}$ orthonormal top eigenvectors of $H$ (in the sense that every vector orthogonal to them has Rayleigh quotient at most each of their eigenvalues), and let $Q$ be the orthogonal projector onto $W$, so that $Q^{(0)}=1-Q$ projects onto the discarded subspace. Then
--   $$
--   \bigl\|Q^{(0)}\sigma Q^{(0)}\bigr\|_\infty\ \le\ \frac1{\Lambda+1}+2\Bigl(\frac\gamma2+\nu\Bigr).
--   $$
--
--   In the paper this follows from Weyl's inequality and the variational principle; together with (3.75)–(3.76) it shows that finite-precision linear algebra preserves the discarded-subspace bound required by Proposition 3.5.
--
--   **Formalization Note** $\|\cdot\|_\infty$ is `AgnosticTNS.opNorm`, and "top eigenvectors" is the platform predicate `AgnosticTNS.IsTopSpan` (as in Lemma 3.2). The paper's $H$ is Hermitian; this hypothesis is not needed, since `IsTopSpan` already provides the eigen-data.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), proof of Proposition 3.10, Eqs. (3.73)-(3.74), p.27; cf. Lemma 3.2, p.19

import Mathlib
import Definitions.hex_61.hex_0b.Def_AgnosticTNS_opNorm
import Definitions.hex_96.hex_7a.Def_AgnosticTNS_IsTopSpan
open Matrix
open scoped ComplexOrder
open AgnosticTNS

namespace AgnosticTNS.Aux.P374

theorem approx_top_subspace_bound {α : Type} [Fintype α] [DecidableEq α] (σ σh H : Matrix α α ℂ)
    (hσ : σ.PosSemidef) (htr : σ.trace.re ≤ 1) (γ ν : ℝ)
    (hγ : opNorm (σ - σh) ≤ γ / 2) (hν : opNorm (H - σh) ≤ ν) (Λ : ℕ) (hΛ : 1 ≤ Λ)
    (W : Submodule ℂ (α → ℂ)) (hW : IsTopSpan H Λ W)
    (Q : Matrix α α ℂ) (hQ : Q * Q = Q) (hQh : Qᴴ = Q)
    (hQW : LinearMap.range Q.mulVecLin = W) :
    opNorm ((1 - Q) * σ * (1 - Q)) ≤ 1 / (Λ + 1) + 2 * (γ / 2 + ν) := by sorry

end AgnosticTNS.Aux.P374
