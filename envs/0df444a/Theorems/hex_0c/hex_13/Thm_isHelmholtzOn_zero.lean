-- Prove2me | Theorems.hex_0c.hex_13.Thm_isHelmholtzOn_zero
-- name    : isHelmholtzOn_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:49.42348+00:00
-- url     : https://prove2.me/theorems/0c13b966-5c03-5f8b-b6a4-e2761e436a67
-- title:
--   is Helmholtz On zero: is Helmholtz On zero
-- statement:
--   The is Helmholtz On zero construction uses the is Helmholtz On zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4625-L4630
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L4625-L4630

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem isHelmholtzOn_zero (k : ℝ) (Ω : Set ℂ) : IsHelmholtzOn k (0 : ℂ → ℂ) Ω := by sorry
