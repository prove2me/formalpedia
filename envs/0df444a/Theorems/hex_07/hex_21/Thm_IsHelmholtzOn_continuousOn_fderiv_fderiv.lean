-- Prove2me | Theorems.hex_07.hex_21.Thm_IsHelmholtzOn_continuousOn_fderiv_fderiv
-- name    : IsHelmholtzOn.continuousOn_fderiv_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:02:33.583565+00:00
-- url     : https://prove2.me/theorems/07210a84-d1b6-517f-b81a-538a4e7961ef
-- title:
--   Is Helmholtz On: continuous On fderiv fderiv
-- statement:
--   The Is Helmholtz On construction uses the continuous On fderiv fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1669-L1671
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1669-L1671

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

theorem IsHelmholtzOn.continuousOn_fderiv_fderiv (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContinuousOn (fderiv ℝ (fderiv ℝ ψ)) (ball 0 R) := by sorry
