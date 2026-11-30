-- Prove2me | Theorems.hex_47.hex_5d.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_eigengap
-- name    : QuantumOnePCA369.PauliPCA.davis_kahan_eigengap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:20.737684+00:00
-- url     : https://prove2.me/theorems/475d2e5d-d4b4-565d-a1b3-0be87d41371d
-- title:
--   Davis–Kahan: $1-|\langle\hat\psi|\phi\rangle|^2\le4\|\xi\|_\infty^2/(\lambda_1-\lambda_2)^2$
-- statement:
--   Let $A$ and $\xi$ be $N\times N$ complex Hermitian matrices with $N\ge2$, and let $\lambda_1(A)>\lambda_2(A)$ be the two largest eigenvalues of $A$, the top one simple. Let $\phi$ be a unit eigenvector of $A$ for $\lambda_1(A)$, and let $\hat\psi$ be a unit top eigenvector of the perturbed matrix $A+\xi$. Then
--
--   $$1-|\langle\hat\psi|\phi\rangle|^2\ \le\ \frac{4\,\|\xi\|_\infty^2}{\big(\lambda_1(A)-\lambda_2(A)\big)^2} .$$
--
--   This is the Davis–Kahan $\sin\theta$ bound stated directly in terms of the eigengap, the form invoked in the proof of Lemma 4.1 with $A=\Pi\sigma\Pi$, the top eigenvector $\phi$ of the compressed spike, and $\hat\psi$ the top eigenvector of $\hat\sigma=\Pi\sigma\Pi+\xi$. Combined with the gap bound $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2$, it gives the second term of Lemma 4.1.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$ in decreasing order. `normSq2`, `braket`, `opNorm` ($=\|\cdot\|_\infty$, the $L^2$ operator norm) and `IsTopEigvec` come from `Def_QuantumOnePCA369_PauliPCA_Basic`. The proof feeds `top_eigvec_complement_rayleigh` into the platform theorem `davis_kahan_sin_theta` with $g=\lambda_1-\lambda_2$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "By Davis-Kahan, $1-|\langle\hat\psi|\phi\rangle|^2\lesssim\Big(\frac{\|\xi\|_\infty}{\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2}\Big)^2$", where the denominator is a lower bound on the eigengap $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)$; Davis–Kahan $\sin\theta$ theorem (Davis–Kahan 1970; Horn–Johnson, Matrix Analysis).

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem davis_kahan_eigengap :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A ξ : Matrix ι ι ℂ) (φ ψhat : ι → ℂ) (hA : A.IsHermitian), ξ.IsHermitian → ∀ (h1 : 1 < Fintype.card ι), normSq2 φ = 1 → A.mulVec φ = (hA.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • φ → hA.eigenvalues₀ ⟨1, h1⟩ < hA.eigenvalues₀ ⟨0, by omega⟩ → IsTopEigvec (A + ξ) ψhat → 1 - Complex.normSq (braket ψhat φ) ≤ 4 * opNorm ξ ^ 2 / (hA.eigenvalues₀ ⟨0, by omega⟩ - hA.eigenvalues₀ ⟨1, h1⟩) ^ 2 := by sorry

end QuantumOnePCA369.PauliPCA
