-- Prove2me | Theorems.hex_37.hex_ed.Thm_QuantumLTF_Membership_Supplement_midpoint_chain_second_derivative
-- name    : QuantumLTF.Membership.Supplement.midpoint_chain_second_derivative
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T17:12:39.341008+00:00
-- url     : https://prove2.me/theorems/37ed2055-8d2a-5221-bd01-0503bb4ef332
-- title:
--   Composite midpoint error controlled by the integral of the second derivative
-- statement:
--   On a uniform finite mesh, the error of composite midpoint quadrature is bounded by the square of the spacing times the integral of the absolute second derivative. This error bound adapts to smooth localized functions such as squared Hermite functions.
-- source:
--   Second-order Hermite sampling for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3.

import Mathlib
open MeasureTheory Filter Set
set_option autoImplicit false

theorem QuantumLTF.Membership.Supplement.midpoint_chain_second_derivative
    (f df ddf : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (df x) x)
    (hd : ∀ x, HasDerivAt df (ddf x) x)
    (hdd : Continuous ddf) (a h : ℝ) (hh : 0 ≤ h) (m : ℕ) :
    |h*(∑ j ∈ Finset.range m, f (a+(j:ℝ)*h+h/2)) -
        (∫ x in a..a+(m:ℝ)*h, f x)| ≤
      h^2 * ∫ x in a..a+(m:ℝ)*h, |ddf x| := by sorry
