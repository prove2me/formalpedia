-- Prove2me | Theorems.hex_33.hex_80.Thm_tsum_sq_cf_le
-- name    : tsum_sq_cf_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:54.00819+00:00
-- url     : https://prove2.me/theorems/3380f472-3ad0-57b6-858b-96308524ce90
-- title:
--   tsum sq cf le: tsum sq cf le
-- statement:
--   The tsum sq cf le construction uses the tsum sq cf le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2202-L2212
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2202-L2212

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem tsum_sq_cf_le {f : ℝ → ℂ} (hf : Continuous f) {B : ℝ} (hB : ∀ θ, ‖f θ‖ ≤ B) :
    ∑' m, ‖cf f m‖ ^ 2 ≤ B ^ 2 := by sorry
