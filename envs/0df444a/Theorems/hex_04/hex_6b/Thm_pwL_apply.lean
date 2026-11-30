-- Prove2me | Theorems.hex_04.hex_6b.Thm_pwL_apply
-- name    : pwL_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:00.636661+00:00
-- url     : https://prove2.me/theorems/046b5c82-854c-42a4-ba37-b9f30d37bd33
-- title:
--   pw L apply: pw L apply
-- statement:
--   The pw L apply construction uses the pw L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4493-L4494
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4493-L4494

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem pwL_apply (ξ z : ℂ) : pwL ξ z = (-(2 * π) : ℂ) * I * (⟪ξ, z⟫_ℝ : ℂ) := by sorry
