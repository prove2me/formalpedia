-- Prove2me | Theorems.hex_00.hex_b6.Thm_QuantumOnePCA369_PauliPCA_density_gap_le_one
-- name    : QuantumOnePCA369.PauliPCA.density_gap_le_one
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:49:47.17937+00:00
-- url     : https://prove2.me/theorems/00b6793e-8a33-5c93-a11c-9f4478bb1e9a
-- title:
--   Density matrices: $1-\lambda_1=\sum_{j\ge2}\lambda_j\ge0$ and $0\le\lambda_1-\lambda_2\le1$ (Theorem 1.1)
-- statement:
--   Let $\rho$ be a $d\times d$ density matrix ($\rho\succeq0$, $\mathrm{tr}\rho=1$) with eigenvalues $\lambda_1\ge\lambda_2\ge\dots\ge\lambda_d$ in decreasing order, and assume $d\ge2$. Then
--
--   1. $1-\lambda_1=\sum_{j\ge2}\lambda_j$;
--   2. $1-\lambda_1\ge0$, i.e. $\lambda_1\le1$;
--   3. $\lambda_2\ge0$;
--   4. $\Delta=\lambda_1-\lambda_2\ge0$;
--   5. $\Delta\le1$.
--
--   These are the spectral facts behind the parameters of Theorem 1.1. The noise part $\nu=\rho-\lambda_1|\psi\rangle\langle\psi|$ has trace $1-\lambda_1$ (item 1), which is at most $\eta=\max(1-\lambda,\varepsilon)$. The spectral gap satisfies $\Delta\le1$ (item 5), which is used when choosing $k$ and $p$ in Algorithm 4.
--
--   **Formalization Note** Mathlib's `eigenvalues₀` lists the eigenvalues in decreasing order indexed from $0$; the indices `i0` and `i1` with values $0$ and $1$ are $\lambda_1$ and $\lambda_2$, and their existence encodes $d\ge2$.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Theorem 1.1 (p. 2): "Let $\rho$ be an unknown $n$-qubit quantum state with top eigenvalue $\lambda$, second eigenvalue $\lambda_2<\lambda$, and top eigenvector $|\psi\rangle$. Let $\Delta=\lambda-\lambda_2$ denote the spectral gap of $\rho$. Let $\varepsilon,\delta>0$, and let $\eta=\max(1-\lambda,\varepsilon)$." and p. 2: "we achieve the same guarantees with any $\Delta,\eta,\varepsilon>0$ such that $\lambda\ge1-\eta$ and $\lambda-\lambda_2\ge\Delta$"; the analysis uses $\mathrm{tr}(\nu)=1-\lambda$ for $\rho=\lambda|\psi\rangle\langle\psi|+\nu$ and $\Delta\le1$.

import Mathlib

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem density_gap_le_one :
    ∀ {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef), ρ.trace = 1 → ∀ (i0 i1 : Fin (Fintype.card (Fin d))), (i0 : ℕ) = 0 → (i1 : ℕ) = 1 → 1 - hρ.isHermitian.eigenvalues₀ i0 = ∑ j ∈ Finset.univ.filter (fun j => j ≠ i0), hρ.isHermitian.eigenvalues₀ j ∧ 0 ≤ 1 - hρ.isHermitian.eigenvalues₀ i0 ∧ 0 ≤ hρ.isHermitian.eigenvalues₀ i1 ∧ 0 ≤ hρ.isHermitian.eigenvalues₀ i0 - hρ.isHermitian.eigenvalues₀ i1 ∧ hρ.isHermitian.eigenvalues₀ i0 - hρ.isHermitian.eigenvalues₀ i1 ≤ 1 := by sorry

end QuantumOnePCA369.PauliPCA
