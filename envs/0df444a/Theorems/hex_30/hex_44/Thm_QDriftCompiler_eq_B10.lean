-- Prove2me | Theorems.hex_30.hex_44.Thm_QDriftCompiler_eq_B10
-- name    : QDriftCompiler.eq_B10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:04.522213+00:00
-- url     : https://prove2.me/theorems/3044b179-cd17-5735-8430-32e3f14a229a
-- title:
--   Eq. (B10) — $d_\diamond(\mathcal U_N,\mathcal E)\le\sum_{n\ge2}\frac1{n!}\big(\frac{2\lambda t}N\big)^n$
-- statement:
--   Setting: $\mathbb C^d$ with $d\times d$ complex matrices as operators; $H=\sum_{j=1}^L h_jH_j$ with $L\ge1$, every $H_j$ Hermitian with $\|H_j\|\le1$ (operator norm), every $h_j>0$, $\lambda=\sum_jh_j$. The qDRIFT channel is $\mathcal E(\rho)=\sum_j\frac{h_j}{\lambda}e^{i\tau H_j}\rho e^{-i\tau H_j}$ with $\tau=\lambda t/N$, $\mathcal U_N(\rho)=e^{itH/N}\rho e^{-itH/N}$, $\mathcal U(\rho)=e^{itH}\rho e^{-itH}$, $\|\mathcal P\|_\diamond=\sup_{\|X\|_1=1}\|(\mathcal P\otimes\mathrm{id}_d)(X)\|_1$ over all operators $X$ on $\mathbb C^d\otimes\mathbb C^d$, and $d_\diamond(\mathcal A,\mathcal B)=\tfrac12\|\mathcal A-\mathcal B\|_\diamond$. For every $t\ge0$ and $N\ge1$, with $x=2\lambda t/N$:
--
--   $$\|\mathcal U_N-\mathcal E\|_\diamond\le\sum_{n\ge2}\frac{x^n}{n!}+\sum_j\frac{h_j}{\lambda}\sum_{n\ge2}\frac{x^n}{n!}=2\sum_{n\ge2}\frac{x^n}{n!},\qquad d_\diamond(\mathcal U_N,\mathcal E)\le\sum_{n\ge2}\frac{x^n}{n!}.$$
--
--   Differences from the source:
--   - generalization: every H_j normalised, ‖H_j‖ = 1 (p. 2) → opNorm (Hs j) ≤ 1; reason: the argument uses only ‖H_j‖ ≤ 1; normalised terms satisfy it, so the statement specializes to the source
--   - generalization: t > 0 (App. B: 'all variables are positive real numbers') → 0 ≤ t; reason: at t = 0 both channels are the identity and every bound is trivially true; positive t is a special case
--   - reading: d(U_N, E) in (B10)-(B13), a symbol not defined separately → diamondDist (d⋄ with the factor ½); reason: the sentence before (B10) says 'Since our definition of diamond distance includes a factor 1/2, we have d(U_N, E) ≤ …', and (B13) writes d⋄(U, E^N) ≤ N d(U_N, E)
--   - encoding: terms j = 1, …, L → j : Fin L (0-based); reason: relabelling of the index set; same instances
--   - encoding: real-valued ‖·‖⋄ and d⋄ → diamondNorm, diamondDist in ℝ≥0∞ (the true supremum), real quantities embedded by ENNReal.ofReal; reason: the supremum is finite for every linear map on a finite-dimensional space, so the values are the source's; ℝ≥0∞ avoids the junk value of a real sSup
--   - generalization: system ℂ^d with d ≥ 1 (pp. 2, 5) → any d : ℕ (d = 0 allowed); reason: at d = 0 every operator space is zero and the statement holds trivially; every d ≥ 1 is a source instance, so it specializes to the source
-- source:
--   arXiv:1811.08017v2, Eq. (B10) (p. 6)

import Mathlib
import Definitions.hex_d4.hex_8a.Def_QDriftCompiler_Channels

open scoped Matrix ComplexOrder Kronecker ENNReal

noncomputable section

namespace QDriftCompiler

open QAlgorithms

/-- arXiv:1811.08017v2, Eq. (B10) (p. 6): with `τ = λt/N`,
`‖U_N − E‖⋄ ≤ Σ_{n≥2} (2λt/N)ⁿ/n! + Σ_j (h_j/λ) Σ_{n≥2} (2λt/N)ⁿ/n! = 2 Σ_{n≥2} (2λt/N)ⁿ/n!`,
hence `d⋄(U_N, E) ≤ Σ_{n≥2} (2λt/N)ⁿ/n!`. -/
theorem eq_B10 {d L : ℕ} (h : Fin L → ℝ) (Hs : Fin L → Op d) (hL : 0 < L) (hh : ∀ j, 0 < h j)
    (hHerm : ∀ j, (Hs j).IsHermitian) (hnorm : ∀ j, opNorm (Hs j) ≤ 1) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) (hN : 1 ≤ N) :
    diamondNorm (expConj (hamiltonian h Hs) (t / N) - qdriftChannel h Hs (lam h * t / N)) ≤
        (∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial)) +
          ∑ j, ENNReal.ofReal (h j / lam h) *
            ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) ∧
    (∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial)) +
          ∑ j, ENNReal.ofReal (h j / lam h) *
            ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) =
        2 * ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) ∧
    diamondDist (expConj (hamiltonian h Hs) (t / N)) (qdriftChannel h Hs (lam h * t / N)) ≤
        ∑' n : ℕ, ENNReal.ofReal ((2 * lam h * t / N) ^ (n + 2) / (n + 2).factorial) := by sorry

end QDriftCompiler
