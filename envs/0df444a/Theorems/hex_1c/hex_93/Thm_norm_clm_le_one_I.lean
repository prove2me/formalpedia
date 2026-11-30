-- Prove2me | Theorems.hex_1c.hex_93.Thm_norm_clm_le_one_I
-- name    : norm_clm_le_one_I
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:49.535022+00:00
-- url     : https://prove2.me/theorems/1c9313ff-ede0-5180-8330-00d91bc84299
-- title:
--   norm clm le one I: norm clm le one I
-- statement:
--   The norm clm le one I construction uses the norm clm le one I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3787-L3798
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3787-L3798

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology

theorem norm_clm_le_one_I (T : ℂ →L[ℝ] ℂ) : ‖T‖ ≤ ‖T 1‖ + ‖T I‖ := by sorry
