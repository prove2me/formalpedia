-- Prove2me | Theorems.hex_01.hex_92.Thm_QuantumOnePCA369_PauliPCA_ky_fan_trace_bound
-- name    : QuantumOnePCA369.PauliPCA.ky_fan_trace_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:52:05.503455+00:00
-- url     : https://prove2.me/theorems/0192501e-9400-5899-8dfb-33f48c8720c0
-- title:
--   Ky Fan: $\mathrm{tr}(V^\dagger AV)\le\sum_{j\le k}\lambda_j(A)$ for isometries $V$
-- statement:
--   Let $A$ be an $N\times N$ complex Hermitian matrix with eigenvalues $\lambda_1(A)\ge\lambda_2(A)\ge\cdots\ge\lambda_N(A)$, and let $V\in\mathbb C^{N\times k}$ be an isometry ($V^\dagger V=I_k$, so $k\le N$). Then
--
--   $$\mathrm{tr}\big(V^\dagger AV\big)\le\sum_{j=1}^{k}\lambda_j(A).$$
--
--   This is Ky Fan's maximum principle. Among all rank-$k$ orthogonal projections $P=VV^\dagger$, the energy $\mathrm{tr}(PA)=\mathrm{tr}(V^\dagger AV)$ is maximized by the projection onto a top-$k$ eigenspace, where equality holds. Algorithm 4 keeps exactly these top-$k$ eigenvectors $V_s$ of each estimate $\hat\rho_s$. The inequality says that no other choice of $k$ orthonormal directions captures more of the estimated energy.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$ in decreasing order, and `Fin.castLE hm j` reads the $j$-th index of $\{0,\dots,k-1\}$ as an index of $\{0,\dots,N-1\}$. The proof uses the platform theorem `cauchy_interlacing_compression`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 4, line 11 (p. 15): "Let $V_s$ be a matrix whose columns are top-$k$ eigenvectors of $\hat\rho_s$", and proof of Lemma 4.2 (p. 13): "Using the spectral property of $\Pi$" (the orthogonal projection onto a top-$k$ eigenspace); Ky Fan's maximum principle (Ky Fan 1949; Horn–Johnson, Matrix Analysis, 2nd ed., Corollary 4.3.39).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem ky_fan_trace_bound :
    ∀ {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (hA : A.IsHermitian) (V : Matrix n m ℂ), Vᴴ * V = 1 → ∀ (hm : Fintype.card m ≤ Fintype.card n), (Vᴴ * A * V).trace.re ≤ ∑ j : Fin (Fintype.card m), hA.eigenvalues₀ (Fin.castLE hm j) := by sorry

end QuantumOnePCA369.PauliPCA
