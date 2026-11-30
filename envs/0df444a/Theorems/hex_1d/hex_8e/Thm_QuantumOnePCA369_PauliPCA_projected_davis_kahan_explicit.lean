-- Prove2me | Theorems.hex_1d.hex_8e.Thm_QuantumOnePCA369_PauliPCA_projected_davis_kahan_explicit
-- name    : QuantumOnePCA369.PauliPCA.projected_davis_kahan_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:17:37.25863+00:00
-- url     : https://prove2.me/theorems/1d8ef73a-1ffa-4e7a-a58e-9d215e7582ea
-- title:
--   Lemma 4.1 with explicit constants: $\sqrt{1-|\langle\hat\psi|\psi\rangle|^2}\le\sqrt{\lambda r/\Delta}+2\|\xi\|/(\Delta-\lambda r)$
-- statement:
--   This is Lemma 4.1 (projected Davis–Kahan) with every hidden constant made explicit, in root-infidelity form.
--
--   Let $\sigma=\lambda|\psi\rangle\langle\psi|+\nu\in\mathbb C^{d\times d}$, where $|\psi\rangle$ is a unit vector, $\lambda>0$, and $\nu\succeq0$ satisfies the spectral tolerance
--   $$\langle\psi|\nu|\psi\rangle=0,\qquad\lambda-\|\nu\|_\infty\ge\Delta>0 .$$
--   Let $\xi$ be Hermitian, let $\Pi$ be an orthogonal projection, and let $|\hat\psi\rangle$ be a top unit eigenvector of $\hat\sigma=\Pi\sigma\Pi+\xi$. Write $r=\|(I-\Pi)|\psi\rangle\|_2^2$. If $\lambda r<\Delta$, then
--   $$\sqrt{1-|\langle\hat\psi|\psi\rangle|^2}\ \le\ \sqrt{\frac{\lambda}{\Delta}\,r}\ +\ \frac{2\,\|\xi\|_\infty}{\Delta-\lambda r}.$$
--
--   When $\lambda r\le\Delta/2$, squaring gives the paper's form
--   $$1-|\langle\hat\psi|\psi\rangle|^2\le\frac{2\lambda}{\Delta}\,r+\frac{32\,\|\xi\|_\infty^2}{\Delta^2}.$$
--   The bound follows the paper's proof: the exact projected bound for the top eigenvector $\phi$ of $\Pi\sigma\Pi$, the gap $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda r$, the Davis–Kahan $\sin\theta$ theorem, and the triangle inequality on root infidelity.
--
--   **Formalization Note** `IsTopEigvec` is the platform's top-eigenvector predicate; `opNorm` is the spectral norm $\|\cdot\|_\infty$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.1 and its proof (pp. 12–13).

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem projected_davis_kahan_explicit :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ψhat : ι → ℂ) (lam Δ : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ),
      normSq2 ψ = 1 → 0 < lam → ν.PosSemidef → braket ψ (ν.mulVec ψ) = 0 →
      0 < Δ → Δ ≤ lam - opNorm ν → ξ.IsHermitian → IsOrthProj Pj →
      IsTopEigvec (Pj * ((lam : ℂ) • Matrix.vecMulVec ψ (star ψ) + ν) * Pj + ξ) ψhat →
      lam * normSq2 ((1 - Pj).mulVec ψ) < Δ →
      Real.sqrt (1 - Complex.normSq (braket ψhat ψ)) ≤
        Real.sqrt (lam / Δ * normSq2 ((1 - Pj).mulVec ψ)) +
          2 * opNorm ξ / (Δ - lam * normSq2 ((1 - Pj).mulVec ψ)) := by sorry

end QuantumOnePCA369.PauliPCA
