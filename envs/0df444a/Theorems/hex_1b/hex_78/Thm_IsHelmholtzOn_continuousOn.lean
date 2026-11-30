-- Prove2me | Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn
-- name    : IsHelmholtzOn.continuousOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:32:19.600357+00:00
-- url     : https://prove2.me/theorems/1b7810e8-5d49-5ba8-b25f-0c4c6c9a51a6
-- title:
--   Is Helmholtz On: continuous On
-- statement:
--   The Is Helmholtz On construction uses the continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1663-L1664
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1663-L1664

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

theorem IsHelmholtzOn.continuousOn (hψ : IsHelmholtzOn k ψ (ball 0 R)) :
    ContinuousOn ψ (ball 0 R) := by sorry
