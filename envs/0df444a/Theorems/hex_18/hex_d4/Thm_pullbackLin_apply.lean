-- Prove2me | Theorems.hex_18.hex_d4.Thm_pullbackLin_apply
-- name    : pullbackLin_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:56:26.221804+00:00
-- url     : https://prove2.me/theorems/18d45837-2c74-53fe-931e-dd1a5f88a96f
-- title:
--   pullback Lin apply: pullback Lin apply
-- statement:
--   The pullback Lin apply construction uses the pullback Lin apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8466-L8467
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L8466-L8467

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem pullbackLin_apply (Ω : Set ℂ) (Φ : ℂ → ℂ) (u : ℂ → ℝ) :
    pullbackLin Ω Φ u = Ω.indicator (fun z => u (Φ z)) := by sorry
