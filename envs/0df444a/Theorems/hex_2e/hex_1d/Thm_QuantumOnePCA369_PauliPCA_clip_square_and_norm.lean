-- Prove2me | Theorems.hex_2e.hex_1d.Thm_QuantumOnePCA369_PauliPCA_clip_square_and_norm
-- name    : QuantumOnePCA369.PauliPCA.clip_square_and_norm
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:29:39.354269+00:00
-- url     : https://prove2.me/theorems/2e1da041-1a2f-5e53-82aa-179c0dfb23ac
-- title:
--   Clipping: $\mathrm{clip}_\mu(X)^2\preceq X^2$ and $\|\mathrm{clip}_\mu(X)\|\le\mu$
-- statement:
--   Let $X$ be a $d\times d$ complex Hermitian matrix, let $\mu\ge0$, and let $\mathrm{clip}_\mu(X)$ be the spectral extension of the scalar map $\mathrm{clip}_\mu(x)=\min\{\mu,\max\{x,-\mu\}\}$: it keeps the eigenvectors of $X$ and clips every eigenvalue to $[-\mu,\mu]$. Then
--
--   1. $\mathrm{clip}_\mu(X)$ is Hermitian;
--   2. $\mathrm{clip}_\mu(X)^2\preceq X^2$ in the Loewner order;
--   3. $\|\mathrm{clip}_\mu(X)\|_\infty\le\mu$.
--
--   These are the two properties of the clipped samples used in Lepskii's method (Lemma 3.2). The Loewner bound (2) gives $\|\mathbb E\,\mathrm{clip}_\mu(X)^2\|\le\|\mathbb EX^2\|\le\beta^2$, the variance input of matrix Bernstein. The norm bound (3) gives the almost-sure bound $\|\mathrm{clip}_\mu(X)-\mathbb E\,\mathrm{clip}_\mu(X)\|\le2\mu$ needed to apply Fact 3.1.
--
--   **Formalization Note** The spectral extension is Mathlib's continuous functional calculus `cfc (clip μ) X`. The order is the Loewner order (`MatrixOrder`) and the norm is the $\ell^2$ operator norm (`Matrix.Norms.L2Operator`). `clip` is the platform definition from `Def_QuantumOnePCA369_PauliPCA_Lepskii`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 7): "Here, we have taken the spectral extension of the scalar map $\mathrm{clip}_\mu(x)=\min\{\mu,\max\{x,-\mu\}\}$ ... Moreover, note that for each $i$, $\|\mathbb E\sum_m(\mathrm{clip}_{\mu_i}(X_{i,m})-\mathbb E\,\mathrm{clip}_{\mu_i}(X_{i,m}))^2\|_\infty\le M\|\mathbb E\,\mathrm{clip}_{\mu_i}(X_{i,m})^2\|_\infty\le M\beta^2$", and the application of Fact 3.1, which requires $\|\mathrm{clip}_{\mu_i}(X)-\mathbb E\,\mathrm{clip}_{\mu_i}(X)\|_\infty\le2\mu_i$.

import Mathlib
import Definitions.hex_1f.hex_47.Def_QuantumOnePCA369_PauliPCA_Lepskii

open scoped Matrix.Norms.L2Operator MatrixOrder

namespace QuantumOnePCA369.PauliPCA

theorem clip_square_and_norm :
    ∀ {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ), X.IsHermitian → ∀ μ : ℝ, 0 ≤ μ → (cfc (clip μ) X).IsHermitian ∧ cfc (clip μ) X * cfc (clip μ) X ≤ X * X ∧ ‖cfc (clip μ) X‖ ≤ μ := by sorry

end QuantumOnePCA369.PauliPCA
