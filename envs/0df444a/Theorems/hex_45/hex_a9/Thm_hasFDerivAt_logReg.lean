-- Prove2me | Theorems.hex_45.hex_a9.Thm_hasFDerivAt_logReg
-- name    : hasFDerivAt_logReg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:05:09.333399+00:00
-- url     : https://prove2.me/theorems/45a950ab-0d96-501b-9374-af18d9d6592a
-- title:
--   has FDeriv At log Reg: has FDeriv At log Reg
-- statement:
--   The has FDeriv At log Reg construction uses the has FDeriv At log Reg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5143-L5157
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5143-L5157

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace

theorem hasFDerivAt_logReg {ε : ℝ} (hε : ε ≠ 0) (y : ℂ) :
    HasFDerivAt (logReg ε) (gradReg ε y) y := by sorry
