-- Prove2me | Theorems.hex_2b.hex_fc.Thm_rankOne_apply
-- name    : rankOne_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:40:24.58313+00:00
-- url     : https://prove2.me/theorems/2bfc95bc-b122-50d0-bd18-d4907b91eec8
-- title:
--   rank One apply: rank One apply
-- statement:
--   The rank One apply construction uses the rank One apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L889-L889
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L889-L889

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology

theorem rankOne_apply (a x : L2N) : rankOne a x = ⟪a, x⟫_ℂ • a := by sorry
