-- Prove2me | Theorems.hex_36.hex_1a.Thm_IsHelmholtzOn_hasFDerivAt
-- name    : IsHelmholtzOn.hasFDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:32:53.120992+00:00
-- url     : https://prove2.me/theorems/361af398-e12a-5613-a72e-c52b9383c295
-- title:
--   Is Helmholtz On: has FDeriv At
-- statement:
--   The Is Helmholtz On construction uses the has FDeriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1653-L1655
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1653-L1655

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

theorem IsHelmholtzOn.hasFDerivAt (hψ : IsHelmholtzOn k ψ (ball 0 R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : HasFDerivAt ψ (fderiv ℝ ψ z) z := by sorry
