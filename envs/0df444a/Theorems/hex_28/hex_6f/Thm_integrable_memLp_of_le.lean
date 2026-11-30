-- Prove2me | Theorems.hex_28.hex_6f.Thm_integrable_memLp_of_le
-- name    : integrable_memLp_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:51.588169+00:00
-- url     : https://prove2.me/theorems/286f7891-1906-5d36-b092-2ac6cba05934
-- title:
--   integrable mem Lp of le: integrable mem Lp of le
-- statement:
--   Functions dominated by `(1 + |ξ|)⁻³` are integrable and square integrable.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3801-L3815
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3801-L3815

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem integrable_memLp_of_le {f : ℂ → ℂ} (hf : AEStronglyMeasurable f) {D : ℝ}
    (hD : ∀ ξ, ‖f ξ‖ ≤ D * (1 + ‖ξ‖) ^ (-3 : ℝ)) : Integrable f ∧ MemLp f 2 := by sorry
