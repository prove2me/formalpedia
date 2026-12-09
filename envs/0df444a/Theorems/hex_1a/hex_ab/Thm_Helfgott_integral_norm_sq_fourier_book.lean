-- Prove2me | Theorems.hex_1a.hex_ab.Thm_Helfgott_integral_norm_sq_fourier_book
-- name    : Helfgott.integral_norm_sq_fourier_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T10:31:52.304591+00:00
-- url     : https://prove2.me/theorems/1aaba74d-0964-5fb5-91e5-8f2c6088b96b
-- title:
--   Plancherel identity for L1 ∩ L2 functions on the real line
-- statement:
--   Let $f:\mathbb R\to\mathbb C$ be integrable with $f\in L^2$. Then the integral Fourier transform satisfies $\int_{\mathbb R}|\hat f(\xi)|^2\,d\xi=\int_{\mathbb R}|f(x)|^2\,dx$. This identifies the integral $\hat f$ with the $L^2$ Fourier transform of $f$ up to a null set, and gives unitarity of the Fourier transform on $L^1\cap L^2$.
-- source:
--   TernaryGoldbach.Prelim.PlancherelReal.integral_norm_sq_fourier

import Mathlib
open MeasureTheory FourierTransform
open scoped ContDiff SchwartzMap

namespace Helfgott

theorem integral_norm_sq_fourier_book {f : ℝ → ℂ} (h1 : Integrable f) (h2 : MemLp f 2) :
    ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by sorry

end Helfgott
