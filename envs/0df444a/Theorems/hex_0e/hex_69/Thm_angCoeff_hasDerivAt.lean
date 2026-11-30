-- Prove2me | Theorems.hex_0e.hex_69.Thm_angCoeff_hasDerivAt
-- name    : angCoeff_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:48:36.336308+00:00
-- url     : https://prove2.me/theorems/0e694008-8331-518d-a279-f23afa5d1631
-- title:
--   ang Coeff has Deriv At: ang Coeff has Deriv At
-- statement:
--   The ang Coeff has Deriv At construction uses the ang Coeff has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1728-L1746
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1728-L1746

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem angCoeff_hasDerivAt (hψ : IsHelmholtzOn k ψ (ball 0 R)) (n : ℤ) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 R) : HasDerivAt (angCoeff ψ n) (angCoeffD ψ n ρ) ρ := by sorry
