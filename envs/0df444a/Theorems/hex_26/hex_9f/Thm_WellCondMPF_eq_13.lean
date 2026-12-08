-- Prove2me | Theorems.hex_26.hex_9f.Thm_WellCondMPF_eq_13
-- name    : WellCondMPF.eq_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:19.377313+00:00
-- url     : https://prove2.me/theorems/269fa8c5-e952-5028-aae3-a068c1fe9468
-- title:
--   Eq. (13) (remainder of a product formula: $\|\mathcal R_{2m}[U_2^j(\Delta/j)-e^{-iH\Delta}]\|\le\frac{2|\Delta\lambda|^{2m+1}}{(2m+1)!}e^{|\Delta\lambda|}$)
-- statement:
--   Let $h_1,\dots,h_N$ be Hermitian operators on a finite-dimensional complex Hilbert space, $H=\sum_ih_i$ and $\lambda=\sum_i\|h_i\|$. For every integer $j\ge1$, every $m\ge0$ and every real $\Delta$,
--
--   $$\big\|\mathcal R_{2m}\big[U_2^j(\Delta/j)-e^{-iH\Delta}\big]\big\|\le\frac{2|\Delta\lambda|^{2m+1}}{(2m+1)!}e^{|\Delta\lambda|},$$
--
--   where $\mathcal R_{2m}[f]$ is $f$ minus its Taylor polynomial of degree $2m$ at $\Delta=0$.
--
--   Differences from the source:
--   - reading: R_{2m}[·] (not defined in the paper) → taylorRemainder (2m): the function minus its degree-2m Taylor polynomial at 0, with iteratedDeriv; reason: the standard meaning; Eq. (14) uses it as the part of order ≥ 2m+1 left after the cancellations of system (4)
--   - encoding: Hermitian matrices h_j (Hamiltonian terms) on a finite-dimensional complex Hilbert space, operator norm → self-adjoint continuous linear maps h_j : E →L[ℂ] E on a finite-dimensional complex inner product space E, with the operator norm and NormedSpace.exp; reason: same operators and norms; E of any finite dimension, N any number of terms
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eq. (13), p. 4 (quoted from its Refs. [3, 10])

import Mathlib
import Definitions.hex_1b.hex_b7.Def_WellCondMPF_ProductFormula
import Definitions.hex_f7.hex_be.Def_WellCondMPF_Remainder

set_option autoImplicit false

namespace WellCondMPF

/-- **Eq. (13)** (remainder of a product formula; arXiv:1907.11679v2, Eq. (13), p. 4, quoted from
its Refs. [3, 10]). Let `h_1, …, h_N` be Hermitian operators on a finite-dimensional complex
Hilbert space, `H = Σ_i h_i` and `λ = Σ_i ‖h_i‖`. For every integer `j ≥ 1`, every `m ≥ 0` and
every real `Δ`, the degree-`2m` Taylor remainder at `0` of `Δ ↦ U_2(Δ/j)^j − e^{−iHΔ}` satisfies
`‖R_{2m}[U_2^j(Δ/j) − e^{−iHΔ}]‖ ≤ 2|Δλ|^{2m+1} e^{|Δλ|} / (2m+1)!`. -/
theorem eq_13 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {N : ℕ} (h : Fin N → (E →L[ℂ] E)) (hh : ∀ i, IsSelfAdjoint (h i))
    (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (Δ : ℝ) :
    ‖taylorRemainder (2 * m)
        (fun δ : ℝ => U2 h (δ / (j : ℝ)) ^ j - evol (hamiltonian h) δ) Δ‖ ≤
      2 * |Δ * lam h| ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) *
        Real.exp |Δ * lam h| := by sorry

end WellCondMPF
