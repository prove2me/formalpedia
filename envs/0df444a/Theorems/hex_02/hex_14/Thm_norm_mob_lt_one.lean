-- Prove2me | Theorems.hex_02.hex_14.Thm_norm_mob_lt_one
-- name    : norm_mob_lt_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:03:22.845399+00:00
-- url     : https://prove2.me/theorems/021430ac-31ba-5edb-8233-55ddb7310206
-- title:
--   norm mob lt one: norm mob lt one
-- statement:
--   The norm mob lt one construction uses the norm mob lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2194-L2206
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2194-L2206

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric

theorem norm_mob_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mob a z‖ < 1 := by sorry
