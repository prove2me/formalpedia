-- Prove2me | Theorems.hex_29.hex_4b.Thm_MaynardLocal_maynard_localFactor_scaled
-- name    : MaynardLocal.maynard_localFactor_scaled
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T14:13:03.824732+00:00
-- url     : https://prove2.me/theorems/294b1506-36c9-5ced-9483-ba30483ca066
-- title:
--   Maynard’s nonexceptional local factor with two logarithmic scales
-- statement:
--   Let $p$ be prime, let $m,q,k$ be natural numbers, and let $h$ be an integer-valued tuple with $k$ coordinates. Define
--
--   $$\Delta_{m,q}=\prod_{h,h'\in\mathcal H}\bigl(mq(h-h')-1\bigr),$$
--
--   with the product over ordered pairs. Suppose $0\le w$, $1<x$, $1<y$, and $w<p$. Assume either $p\le y$ and $p\nmid\Delta_{m,q}$, or $p>y$. In the compressed local primed sum, whose nonzero configurations encode the same pairwise coprimality and cross-divisibility restrictions as Maynard, every natural divisor variable is $1$ or $p$, and the denominator is the LCM rather than a totient.
--
--   Set $s_\ell=(1+i\xi_\ell)/\log x$, $s'_\ell=(1+i\xi'_\ell)/\log x$, $r_\ell=(1+i\tau_\ell)/\log y$, and $r'_\ell=(1+i\tau'_\ell)/\log y$, with logarithms taken separately. For
--
--   $$A_\ell=p^{-1-s_\ell},\quad B_\ell=p^{-1-s'_\ell},\quad C_\ell=p^{-1-s_\ell-s'_\ell},$$
--   $$D_\ell=p^{-1-r_\ell},\quad E_\ell=p^{-1-r'_\ell},\quad F_\ell=p^{-1-r_\ell-r'_\ell},$$
--
--   the exact identity is
--
--   $$K_p=1+\sum_{\ell=1}^k(-A_\ell-B_\ell+C_\ell-D_\ell-E_\ell+F_\ell).$$
--
--   Thus there are $1+6k$ configurations, including the two paired terms $C_\ell$ and $F_\ell$ at the common-LCM scale. The branch $p>y$ does not require coprimality with $\Delta_{m,q}$. This is a finite combinatorial identity, not an asymptotic estimate or a global Euler-product theorem.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, the primed local sum preceding (6.8), pp. 8–9, and the nonexceptional alternatives in (6.9), p. 9.

import Definitions.hex_98.hex_6a.Def_MaynardLocalCore

set_option autoImplicit false

namespace MaynardLocal

theorem maynard_localFactor_scaled {w y x : ℝ} {p m q k : ℕ} {h : Fin k → ℤ}
    (hp : p.Prime) (hw : 0 ≤ w) (_hx : 1 < x) (hy : 1 < y) (hpw : w < (p : ℝ))
    (hcase : ((p : ℝ) ≤ y ∧ ¬ (p : ℤ) ∣ Delta m q h) ∨ y < (p : ℝ))
    (ξ ξ' τ τ' : Fin k → ℝ) :
    localSum p (primorial ⌊w⌋₊) (primorial ⌊y⌋₊) m q h
      (frequency (Real.log x) ξ) (frequency (Real.log x) ξ')
      (frequency (Real.log y) τ) (frequency (Real.log y) τ') =
      1 + ∑ i, (
        -(p : ℂ) ^ (-1 - frequency (Real.log x) ξ i) -
          (p : ℂ) ^ (-1 - frequency (Real.log x) ξ' i) +
          (p : ℂ) ^ (-1 - frequency (Real.log x) ξ i -
            frequency (Real.log x) ξ' i)
        -(p : ℂ) ^ (-1 - frequency (Real.log y) τ i) -
          (p : ℂ) ^ (-1 - frequency (Real.log y) τ' i) +
          (p : ℂ) ^ (-1 - frequency (Real.log y) τ i -
            frequency (Real.log y) τ' i)) := by
  sorry
