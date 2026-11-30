-- Prove2me | Theorems.hex_32.hex_ed.Thm_CKKSPrecision_FourierUnits_Aux_circulant_solve
-- name    : CKKSPrecision.FourierUnits.Aux.circulant_solve
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T01:03:26.604082+00:00
-- url     : https://prove2.me/theorems/32edfc64-4a8d-582c-b3be-3dca4ebfba47
-- title:
--   Fourier solution of the circular convolution equation
-- statement:
--   Let $r\ge1$, let $\ell\in\mathbb R^r$ satisfy $\widehat\ell_k\ne0$ for $1\le k<r$, and let $t\in\mathbb R^r$ have coordinate sum zero. Here $\widehat z_k=\sum_{j}z_je^{-2\pi ijk/r}$ and $(\mathcal F^{-1}w)_j=\frac1r\sum_k w_ke^{2\pi ijk/r}$. Define $\widehat a_0=0$, $\widehat a_k=\widehat t_k/\widehat\ell_k$ $(1\le k<r)$ and $a=\mathcal F^{-1}\widehat a$. Then
--
--   1. $a$ is real: $\operatorname{Im}a_j=0$ for all $j$;
--   2. $a$ solves the circular convolution equation
--   $$
--   \sum_{k=0}^{r-1}\ell_{j-k}\,\operatorname{Re}a_k=t_j\qquad(0\le j<r),
--   $$
--   indices modulo $r$.
--
--   This is the Fourier step in the proof of Theorem 4.1 of the source: conjugate symmetry of the transforms of real vectors makes $a$ real, and since $\widehat t_0=0$, Fourier inversion gives $\sum_k\ell_{j-k}a_k=t_j$.
--
--   **Formalization Note** Index subtraction $j-k$ is modular subtraction in `Fin r`; the transforms are the mission's `fourier` and `inverseFourier`.
-- source:
--   Liang, Liu, Fang, Ding, A New Approach to Reducing Modulus Requirements in Homomorphic Computation: Precision Allocation in CKKS, STOC 2027 submission #148, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/148.pdf, Theorem 4.1 proof, p. 8

import Definitions.hex_45.hex_3d.Def_CKKSPrecision_FourierUnits_fourier_construction

set_option autoImplicit false

namespace CKKSPrecision.FourierUnits.Aux

open CKKSPrecision.FourierUnits

theorem circulant_solve (r : ℕ+) (ℓ : Fin (r : ℕ) → ℝ)
    (hℓ : ∀ k : Fin (r : ℕ), 0 < k.val → fourier r (fun j => (ℓ j : ℂ)) k ≠ 0)
    (t : Fin (r : ℕ) → ℝ) (ht : t ∈ H (Fin (r : ℕ))) :
    (∀ j : Fin (r : ℕ), (inverseFourier r (fun k => if k.val = 0 then 0 else
        fourier r (fun i => (t i : ℂ)) k / fourier r (fun i => (ℓ i : ℂ)) k) j).im = 0) ∧
    ∀ j : Fin (r : ℕ), ∑ k : Fin (r : ℕ), ℓ (j - k) * (inverseFourier r (fun k => if k.val = 0 then 0 else
        fourier r (fun i => (t i : ℂ)) k / fourier r (fun i => (ℓ i : ℂ)) k) k).re = t j := by sorry

end CKKSPrecision.FourierUnits.Aux
