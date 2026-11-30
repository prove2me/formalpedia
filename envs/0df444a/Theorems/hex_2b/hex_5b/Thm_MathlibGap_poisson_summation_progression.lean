-- Prove2me | Theorems.hex_2b.hex_5b.Thm_MathlibGap_poisson_summation_progression
-- name    : MathlibGap.poisson_summation_progression
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T18:35:26.02821+00:00
-- url     : https://prove2.me/theorems/2b5b14aa-74e4-5a59-9d2c-643aa71bce65
-- title:
--   Poisson summation in a residue class, with $C^2_c$ Fourier decay
-- statement:
--   Let $\varphi:\mathbb R\to\mathbb C$ be twice continuously differentiable with compact support, let $q\ge1$, and write $e(x)=e^{2\pi i x}$ and
--   $$\hat\varphi(\xi)=\int_{\mathbb R}\varphi(x)\,e(-x\xi)\,dx .$$
--   Then the following four statements hold.
--
--   (a) For every integer $k_0$,
--   $$\sum_{k\equiv k_0 \ (\mathrm{mod}\ q)}\varphi(k)=\frac1q\sum_{v\in\mathbb Z}\hat\varphi\Big(\frac vq\Big)\,e\Big(\frac{vk_0}{q}\Big).$$
--
--   (b) For every function $\chi:\mathbb Z/q\mathbb Z\to\mathbb C$,
--   $$\sum_{m\in\mathbb Z}\varphi(m)\,\chi(m)=\frac1q\sum_{u\in\mathbb Z}\hat\varphi\Big(\frac uq\Big)\sum_{x\in\mathbb Z/q\mathbb Z}\chi(x)\,e\Big(\frac{ux}{q}\Big).$$
--
--   (c) For every real $\xi$, $|\hat\varphi(\xi)|\le\|\varphi\|_1$.
--
--   (d) For every real $\xi\ne0$,
--   $$|\hat\varphi(\xi)|\le\frac{\|\varphi''\|_1}{(2\pi\xi)^2}.$$
--
--   The sums in (a) and (b) are `tsum`s over $\mathbb Z$; part (d) makes them absolutely convergent. In Lean $e(x/q)$ is `ZMod.stdAddChar` on `ZMod q`.
-- source:
--   Poisson summation formula, e.g. H. Iwaniec and E. Kowalski, Analytic Number Theory, AMS Colloquium Publications 53 (2004), Chapter 4; the decay bounds follow by integrating by parts twice. Formalized for Prove2Me, Lindelöf hypothesis mission, milestone 17 (fourth moment of zeta).

import Mathlib

open scoped FourierTransform

namespace MathlibGap

theorem poisson_summation_progression (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (q : ℕ) [NeZero q] :
    (∀ k₀ : ℤ, ∑' k : ℤ, (if (k : ZMod q) = (k₀ : ZMod q) then φ k else 0) =
      1 / (q : ℂ) * ∑' v : ℤ, 𝓕 φ ((v : ℝ) / q) * ZMod.stdAddChar (((v * k₀ : ℤ)) : ZMod q)) ∧
    (∀ χ : ZMod q → ℂ, ∑' m : ℤ, φ m * χ (m : ZMod q) =
      1 / (q : ℂ) * ∑' u : ℤ, 𝓕 φ ((u : ℝ) / q) *
        ∑ x : ZMod q, χ x * ZMod.stdAddChar ((u : ZMod q) * x)) ∧
    (∀ ξ : ℝ, ‖𝓕 φ ξ‖ ≤ ∫ x : ℝ, ‖φ x‖) ∧
    (∀ ξ : ℝ, ξ ≠ 0 → ‖𝓕 φ ξ‖ ≤ (∫ x : ℝ, ‖iteratedDeriv 2 φ x‖) / (2 * Real.pi * ξ) ^ 2) := by sorry

end MathlibGap
