-- Prove2me | Theorems.hex_23.hex_6a.Thm_gradInner_self
-- name    : gradInner_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:18:52.306339+00:00
-- url     : https://prove2.me/theorems/236acaab-cd0b-5fb3-9b8f-45c37a47304d
-- title:
--   grad Inner self: grad Inner self
-- statement:
--   The grad Inner self construction uses the grad Inner self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8061-L8062
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8061-L8062

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem gradInner_self (L : ℂ →L[ℝ] ℝ) : gradInner L L = ‖L‖ ^ 2 := by sorry
