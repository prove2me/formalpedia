-- Prove2me | Theorems.hex_26.hex_ca.Thm_QuantumOnePCA369_PauliPCA_top_eigvec_complement_rayleigh
-- name    : QuantumOnePCA369.PauliPCA.top_eigvec_complement_rayleigh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:38:40.836397+00:00
-- url     : https://prove2.me/theorems/26ca3708-5b37-5e11-90a9-9949cc3e9fbe
-- title:
--   $\langle y|A|y\rangle\le\lambda_2(A)\|y\|^2$ on $\phi^\perp$ for a top eigenvector $\phi$
-- statement:
--   Let $A$ be an $N\times N$ complex Hermitian matrix with $N\ge2$ and eigenvalues $\lambda_1(A)\ge\lambda_2(A)\ge\cdots$, and suppose the top eigenvalue is simple: $\lambda_2(A)<\lambda_1(A)$. Let $\phi\ne0$ be an eigenvector for the top eigenvalue, $A\phi=\lambda_1(A)\phi$. Then for every $y$ orthogonal to $\phi$,
--
--   $$\langle y|A|y\rangle\ \le\ \lambda_2(A)\,\|y\|^2 .$$
--
--   Equivalently, $A$ restricted to $\phi^\perp$ has Rayleigh quotient at most $\lambda_2(A)=\lambda_1(A)-g$, where $g=\lambda_1-\lambda_2$ is the eigengap. This is exactly the hypothesis on the unperturbed matrix in the Davis–Kahan $\sin\theta$ bound (`davis_kahan_sin_theta`). With it, Davis–Kahan applies to $\Pi\sigma\Pi$ with the gap $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2$ of Lemma 4.1.
--
--   **Formalization Note** `eigenvalues₀` lists the eigenvalues in decreasing order, indexed from $0$, so $\lambda_1,\lambda_2$ are indices $0,1$. $\langle y|A|y\rangle$ is the real part of `star y ⬝ᵥ (A *ᵥ y)`. The proof uses the platform theorem `hermitian_courant_fischer`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "Hence, $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2$. By Davis-Kahan, $1-|\langle\hat\psi|\phi\rangle|^2\lesssim\big(\frac{\|\xi\|_\infty}{\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2}\big)^2$" — the eigengap enters Davis–Kahan through the Rayleigh bound on the orthogonal complement of the top eigenvector (Courant–Fischer; Horn–Johnson, Matrix Analysis, 2nd ed., Theorem 4.2.6).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem top_eigvec_complement_rayleigh :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (h1 : 1 < Fintype.card n) (φ : n → ℂ), φ ≠ 0 → A *ᵥ φ = (hA.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • φ → hA.eigenvalues₀ ⟨1, h1⟩ < hA.eigenvalues₀ ⟨0, by omega⟩ → ∀ y : n → ℂ, star φ ⬝ᵥ y = 0 → (star y ⬝ᵥ (A *ᵥ y)).re ≤ hA.eigenvalues₀ ⟨1, h1⟩ * (star y ⬝ᵥ y).re := by sorry

end QuantumOnePCA369.PauliPCA
