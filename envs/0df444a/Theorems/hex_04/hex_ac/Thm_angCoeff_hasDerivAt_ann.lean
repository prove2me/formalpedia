-- Prove2me | Theorems.hex_04.hex_ac.Thm_angCoeff_hasDerivAt_ann
-- name    : angCoeff_hasDerivAt_ann
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:57.908134+00:00
-- url     : https://prove2.me/theorems/04acb1b6-5cea-5e6f-8375-b45313bc4044
-- title:
--   ang Coeff has Deriv At ann: ang Coeff has Deriv At ann
-- statement:
--   The ang Coeff has Deriv At ann construction uses the ang Coeff has Deriv At ann property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2820-L2838
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2820-L2838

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

theorem angCoeff_hasDerivAt_ann (hψ : IsHelmholtzOn k ψ (annulus a b)) (n : ℤ) {ρ : ℝ}
    (ha : 0 ≤ a) (hρ : ρ ∈ Ioo a b) : HasDerivAt (angCoeff ψ n) (angCoeffD ψ n ρ) ρ := by sorry
