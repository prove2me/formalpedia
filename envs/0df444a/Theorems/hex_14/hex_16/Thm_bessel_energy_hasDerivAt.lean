-- Prove2me | Theorems.hex_14.hex_16.Thm_bessel_energy_hasDerivAt
-- name    : bessel_energy_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:05.215766+00:00
-- url     : https://prove2.me/theorems/14166f8d-a529-57d8-b83e-955f6411ac31
-- title:
--   bessel energy has Deriv At: bessel energy has Deriv At
-- statement:
--   Energy identity for Bessel's equation.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3262-L3289
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3262-L3289

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal
open MeasureTheory Set Real Metric Complex Filter Topology

theorem bessel_energy_hasDerivAt {k : ℝ} {n : ℤ} {f f' : ℝ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : HasDerivAt f (f' ρ) ρ)
    (hf' : HasDerivAt f' (-(f' ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * f ρ) ρ) :
    HasDerivAt (fun r : ℝ => r * (‖f' r + f r / (2 * r)‖ ^ 2 + k ^ 2 * ‖f r‖ ^ 2))
      (((n : ℝ) ^ 2 - 1 / 4) / ρ *
        (star (f ρ) * (f' ρ + f ρ / (2 * ρ)) + star (f' ρ + f ρ / (2 * ρ)) * f ρ)).re ρ := by sorry
