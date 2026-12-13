-- Prove2me | Theorems.hex_2c.hex_40.Thm_OptLindbladSim_lemma_6_3
-- name    : OptLindbladSim.lemma_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:26.962498+00:00
-- url     : https://prove2.me/theorems/2c403a16-bdc0-5270-b22f-efa47014b633
-- title:
--   Lemma 6.3 — coefficient identity Q_q = Σ_{N=1}^{20q} λ_N g_N with Σλ_N = 1 and Σ|λ_N| = 2
-- statement:
--   For every integer $q\ge1$, with $Q_q=F_qg_{12q}=\sum_ke_k\zeta^k$ and $\lambda_N=N(e_{N-1}-e_N)$: $Q_q=\sum_{N=1}^{20q}\lambda_Ng_N$ as polynomials, $\lambda_N=0$ for $N>20q$, $\sum_{N=1}^{20q}\lambda_N=1$ and $\sum_{N=1}^{20q}|\lambda_N|=2$ (82).
--
--   Differences from the source:
--   - encoding: Σ_N λ_N and Σ_N |λ_N| over all N ≥ 1 → sums over N ∈ [1, 20q] together with λ_N = 0 for N > 20q; reason: equivalent: the remaining terms vanish (proof, p. 27)
--   - encoding: polynomials in ζ → Polynomial ℝ (real coefficients); reason: the coefficients e_k, λ_N are real
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Lemma 6.3, p. 27

import Definitions.hex_16.hex_a4.Def_OptLindbladSim_Polynomials

set_option autoImplicit false
set_option synthInstance.maxSize 4096
open scoped Matrix ComplexConjugate ComplexOrder

namespace OptLindbladSim

/-- Lemma 6.3 (Coefficient identity), arXiv:2609.18757v2, p. 27: for every integer `q ≥ 1`,
`Q_q = Σ_{N=1}^{20q} λ_N g_N` with `Σ_N λ_N = 1` and `Σ_N |λ_N| = 2` (82); the sums run over all
`N ≥ 1`, since `λ_N = 0` for `N > 20q`. -/
theorem lemma_6_3 (q : ℕ) (hq : 1 ≤ q) :
    QPoly q = ∑ N ∈ Finset.Icc 1 (20 * q), Polynomial.C (lamCoef q N) * gPoly N ∧
    (∀ N : ℕ, 20 * q < N → lamCoef q N = 0) ∧
    ∑ N ∈ Finset.Icc 1 (20 * q), lamCoef q N = 1 ∧
    ∑ N ∈ Finset.Icc 1 (20 * q), |lamCoef q N| = 2 := by sorry

end OptLindbladSim
