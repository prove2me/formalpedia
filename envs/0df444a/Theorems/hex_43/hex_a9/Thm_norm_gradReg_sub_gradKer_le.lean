-- Prove2me | Theorems.hex_43.hex_a9.Thm_norm_gradReg_sub_gradKer_le
-- name    : norm_gradReg_sub_gradKer_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:46.218019+00:00
-- url     : https://prove2.me/theorems/43a97127-9048-5295-b080-907765df1148
-- title:
--   norm grad Reg sub grad Ker le: norm grad Reg sub grad Ker le
-- statement:
--   The norm grad Reg sub grad Ker le construction uses the norm grad Reg sub grad Ker le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5173-L5190
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5173-L5190

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem norm_gradReg_sub_gradKer_le {ε : ℝ} (y : ℂ) : ‖gradReg ε y - gradKer y‖ ≤ ‖y‖⁻¹ := by sorry
