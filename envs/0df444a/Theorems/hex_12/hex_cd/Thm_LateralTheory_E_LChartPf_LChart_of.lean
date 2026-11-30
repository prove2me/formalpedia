-- Prove2me | Theorems.hex_12.hex_cd.Thm_LateralTheory_E_LChartPf_LChart_of
-- name    : LateralTheory.E.LChartPf.LChart_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:03.766124+00:00
-- url     : https://prove2.me/theorems/12cd6a77-471c-53d2-b941-f5436643641c
-- title:
--   LChart Pf: LChart of
-- statement:
--   The LChart Pf construction uses the LChart of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LChartPf.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LChartPf.lean#L23-L26

import Definitions.hex_bd.hex_28.Def_Development_EtaleCohomology_EtaleSheaves_LEtaleLiftPf
import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LChartPf

theorem LateralTheory.E.LChartPf.LChart_of (h1 : LIdemLift) (h2 : LSurjChart) : LateralTheory.E.LEtaleLiftPf.LChart := by sorry
