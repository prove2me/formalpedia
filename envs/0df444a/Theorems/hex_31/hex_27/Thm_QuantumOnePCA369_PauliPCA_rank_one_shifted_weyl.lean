-- Prove2me | Theorems.hex_31.hex_27.Thm_QuantumOnePCA369_PauliPCA_rank_one_shifted_weyl
-- name    : QuantumOnePCA369.PauliPCA.rank_one_shifted_weyl
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:13:55.257855+00:00
-- url     : https://prove2.me/theorems/3127f887-fc9e-5a2c-8f26-1cf73ff4a8da
-- title:
--   Rank-one interlacing with Weyl perturbation: $\lambda_{j+1}(A)\le\lambda_j(B)+\varepsilon$ if $A\le B+\varepsilon$ on $v^\perp$
-- statement:
--   Let $A,B$ be Hermitian $n\times n$ complex matrices with eigenvalues $\lambda_1(A)\ge\lambda_2(A)\ge\dots$ and $\lambda_1(B)\ge\lambda_2(B)\ge\dots$ in decreasing order. Let $v\in\mathbb C^n$ and $\varepsilon\in\mathbb R$, and suppose that on the hyperplane $v^\perp$
--
--   $$\langle x|A|x\rangle\le\langle x|B|x\rangle+\varepsilon\,\|x\|^2\qquad\text{for all }x\text{ with }\langle v|x\rangle=0 .$$
--
--   Then for every $j\ge1$ with $j+1\le n$,
--
--   $$\lambda_{j+1}(A)\le\lambda_j(B)+\varepsilon .$$
--
--   This combines Weyl's inequality and rank-one interlacing into one statement. If $A=B+\lambda|v\rangle\langle v|+\xi$ with $\langle x|\xi|x\rangle\le\varepsilon\|x\|^2$, the hypothesis holds because the rank-one term vanishes on $v^\perp$. This gives the step $\lambda_{k+1}(\hat\sigma)\le\lambda_k(\nu)+\|\xi\|_\infty$ in the proof of Lemma 4.2. With $\varepsilon=0$ it is the rank-one interlacing inequality used in Lemma 4.1.
--
--   **Formalization Note** Mathlib's `eigenvalues₀` lists eigenvalues in decreasing order indexed from $0$, so `eigenvalues₀ ⟨j+1,_⟩` is $\lambda_{j+2}$ and `eigenvalues₀ ⟨j,_⟩` is $\lambda_{j+1}$ in the 1-indexed notation; the statement is the same inequality with indices shifted by one.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 13): "By Weyl's inequality and rank-1 interlacing, $\lambda_{k+1}(\hat\sigma)\le\lambda_{k+1}(\sigma)+\|\xi\|_\infty\le\lambda_k(\nu)+\|\xi\|_\infty$", and proof of Lemma 4.1 (p. 13): "by rank-1 interlacing, $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty$".

import Mathlib

open scoped ComplexOrder
open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem rank_one_shifted_weyl :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian) (v : n → ℂ) (ε : ℝ), (∀ x : n → ℂ, star v ⬝ᵥ x = 0 → (star x ⬝ᵥ (A *ᵥ x)).re ≤ (star x ⬝ᵥ (B *ᵥ x)).re + ε * (star x ⬝ᵥ x).re) → ∀ (j : ℕ) (hj : j + 1 < Fintype.card n), hA.eigenvalues₀ ⟨j + 1, hj⟩ ≤ hB.eigenvalues₀ ⟨j, by omega⟩ + ε := by sorry

end QuantumOnePCA369.PauliPCA
