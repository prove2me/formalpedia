-- Prove2me | Theorems.hex_0b.hex_5f.Thm_cutB_eq_zero
-- name    : cutB_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:08:25.862316+00:00
-- url     : https://prove2.me/theorems/0b5fb9eb-9c0a-568f-9743-763bb4b79a5d
-- title:
--   cut B eq zero: cut B eq zero
-- statement:
--   The cut B eq zero construction uses the cut B eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7492-L7493
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L7492-L7493

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem cutB_eq_zero {t : ℝ} (ht : 0 < t) {z : ℂ} (h : 1 - ‖z‖ ^ 2 ≤ t) : cutB t z = 0 := by sorry
