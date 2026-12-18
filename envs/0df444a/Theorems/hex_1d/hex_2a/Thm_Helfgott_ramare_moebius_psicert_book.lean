-- Prove2me | Theorems.hex_1d.hex_2a.Thm_Helfgott_ramare_moebius_psicert_book
-- name    : Helfgott.ramare_moebius_psicert_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T03:44:49.384798+00:00
-- url     : https://prove2.me/theorems/1d2a6fe3-c9cd-50f7-98fc-794616236ada
-- title:
--   Explicit Chebyshev psi bound (Helfgott's input (P))
-- statement:
--   Helfgott's input $(P)$ for the Möbius estimate of Theorem 7*. Let $\psi(x)=\sum_{n\le x}\Lambda(n)$ be the Chebyshev function. The claim is the explicit certificate
--   $$\left|\psi(x)-x\right|\le \tfrac45\sqrt{x}\qquad(1500\le x\le 10^{10}).$$
--   Below $10^{10}$ this is verified by computation together with the zero-free-region/zero-density input, while the range $x>10^{10}$ is handled separately by the classical explicit bounds; the constant $4/5$ is the one that makes the Abel summation in $(M)(m)$ yield the target $0.03/\log x$. Together with $(S)$, $(M)$, $(m)$ and the finite Riemann-hypothesis verification up to height $1894438.5122$, this proposition implies `Helfgott.ramare_moebius_book`.
-- source:
--   Helfgott, The ternary Goldbach conjecture, arXiv:1501.05438, Section 5.1 (estimate (5.6a*)); label (P) in the RSBounds formalization note Moebius003

import Mathlib

open Finset Real

namespace Helfgott

/-- Helfgott's input (P): the explicit Chebyshev-$\psi$ certificate used by the $\mathrm{M}\ddot{}$obius estimate in `Moebius003`. -/
theorem ramare_moebius_psicert_book :
    ∀ x : ℝ, 1500 ≤ x → x ≤ (10 : ℝ) ^ 10 → |Chebyshev.psi x - x| ≤ 4 / 5 * Real.sqrt x := by sorry

end Helfgott
