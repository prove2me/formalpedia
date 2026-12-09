-- Prove2me | Theorems.hex_45.hex_1c.Thm_HKOT23_FiniteSampler_exact_rational_product
-- name    : HKOT23.FiniteSampler.exact_rational_product
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:54:02.067778+00:00
-- url     : https://prove2.me/theorems/451c4074-0431-51b7-a5a3-206cc469d513
-- title:
--   Common denominator of a finite rational word
-- statement:
--   The Gaussian numerator fold equals the exact product of normalized gate matrices with denominator five to the word length.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge

set_option autoImplicit false
set_option linter.all false

open Matrix

theorem HKOT23.FiniteSampler.exact_rational_product (d : ℕ) (g : List (Section5IntegerMatrix d)) :
    (g.map (fun N => (5:ℂ)⁻¹ • N.toRational.toComplex)).reverse.prod =
      ((5:ℂ)^g.length)⁻¹ •
        (g.foldl (fun A B => B.mul A) (Section5IntegerMatrix.one d)).toRational.toComplex := by sorry
