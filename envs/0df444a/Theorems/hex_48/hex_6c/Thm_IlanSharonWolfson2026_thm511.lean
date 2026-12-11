-- Prove2me | Theorems.hex_48.hex_6c.Thm_IlanSharonWolfson2026_thm511
-- name    : IlanSharonWolfson2026.thm511
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:49:33.962543+00:00
-- url     : https://prove2.me/theorems/486c4fd2-0c9e-53e3-af7e-e36dd8a9da62
-- title:
--   Theorem 5.1.1: exact hiding below $d_0$, onset $2^{1-d_0}|\sin(d_0\delta/2)|$, and indistinguishability at every $t$
-- statement:
--   Let $K\ge1$ and $g\ge1$, and let $\sigma_t(\varphi)$ be the eavesdropper's state for $t$ copies of the $g$-qubit GHZ carrier of phase $\varphi$ under the uniform cyclic key ($K$ labels, angles $2\pi a/K$); $d_0=K/\gcd(K,g)$. (i) For $t<d_0$, $\sigma_t(\varphi)=\sigma_t(\theta)$ for all $\varphi,\theta$. (ii) At $t=d_0$, $\Delta(\sigma_{d_0}(\varphi),\sigma_{d_0}(\theta))=2^{1-d_0}|\sin(d_0\delta/2)|$ with $\delta=\varphi-\theta$. (iii) $\sigma_t(\varphi)=\sigma_t(\theta)$ for every $t$ exactly when $e^{id_0\varphi}=e^{id_0\theta}$; otherwise the states differ for every $t\ge d_0$.
-- source:
--   M. Ilan, N. Sharon, I. Wolfson, Perfect Secrecy under Quantum Key Reuse: Copy Thresholds, Onset, and Noise, arXiv:2612.05730v1 (2026), Theorem 5.1.1

import Definitions.hex_b8.hex_df.Def_IlanSharonWolfson2026_Defs
import Mathlib

namespace IlanSharonWolfson2026

theorem thm511 {K g : ℕ} (hK : 1 ≤ K) (hg : 1 ≤ g) :
    (∀ t : ℕ, t < d0 K g → ∀ φ θ : ℝ, sigma K t g φ = sigma K t g θ) ∧
    (∀ φ θ : ℝ, ∃ h : (sigma K (d0 K g) g φ - sigma K (d0 K g) g θ).IsHermitian,
      traceDist _ _ h = 2 / 2 ^ d0 K g * |Real.sin (d0 K g * (φ - θ) / 2)|) ∧
    (∀ φ θ : ℝ, ((∀ t : ℕ, sigma K t g φ = sigma K t g θ) ↔
        Complex.exp (d0 K g * φ * Complex.I) = Complex.exp (d0 K g * θ * Complex.I)) ∧
      (Complex.exp (d0 K g * φ * Complex.I) ≠ Complex.exp (d0 K g * θ * Complex.I) →
        ∀ t : ℕ, d0 K g ≤ t → sigma K t g φ ≠ sigma K t g θ)) := by sorry

end IlanSharonWolfson2026
