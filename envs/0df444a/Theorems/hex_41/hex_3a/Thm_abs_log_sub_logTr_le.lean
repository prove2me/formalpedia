-- Prove2me | Theorems.hex_41.hex_3a.Thm_abs_log_sub_logTr_le
-- name    : abs_log_sub_logTr_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:19.839133+00:00
-- url     : https://prove2.me/theorems/413a32a7-7117-5ffb-86ed-952bb08a1cbd
-- title:
--   abs log sub log Tr le: abs log sub log Tr le
-- statement:
--   The abs log sub log Tr le construction uses the abs log sub log Tr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6931-L6940
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6931-L6940

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem abs_log_sub_logTr_le {t x : ℝ} (hx : 0 < x) (ht1 : t ≤ 1) :
    |Real.log x - logTr t x| ≤ if x < t then |Real.log x| else 0 := by sorry
