-- Prove2me | Theorems.hex_37.hex_be.Thm_IsHelmholtzOn_continuousOn_fderiv
-- name    : IsHelmholtzOn.continuousOn_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:50:04.407377+00:00
-- url     : https://prove2.me/theorems/37bee6d1-f481-5d24-a598-1d5e841a8186
-- title:
--   Is Helmholtz On: continuous On fderiv
-- statement:
--   The Is Helmholtz On construction uses the continuous On fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1666-L1667
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1666-L1667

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

theorem IsHelmholtzOn.continuousOn_fderiv (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContinuousOn (fderiv ℝ ψ) (ball 0 R) := by sorry
