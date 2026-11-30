-- Prove2me | Theorems.hex_35.hex_9f.Thm_angCoeff_bessel_ann
-- name    : angCoeff_bessel_ann
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:32:12.559133+00:00
-- url     : https://prove2.me/theorems/359fcb60-3789-5e49-814b-8ca40e7ea583
-- title:
--   ang Coeff bessel ann: ang Coeff bessel ann
-- statement:
--   **Separation of variables on annuli.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2959-L2965
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2959-L2965

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}

theorem angCoeff_bessel_ann (hψ : IsHelmholtzOn k ψ (annulus a b)) (n : ℤ) (ha : 0 ≤ a) {ρ : ℝ}
    (hρ : ρ ∈ Ioo a b) :
    HasDerivAt (angCoeff ψ n) (angCoeffD ψ n ρ) ρ ∧
      HasDerivAt (angCoeffD ψ n)
        (-(angCoeffD ψ n ρ) / ρ - ((k : ℂ) ^ 2 - (n : ℂ) ^ 2 / (ρ : ℂ) ^ 2) * angCoeff ψ n ρ) ρ := by sorry
