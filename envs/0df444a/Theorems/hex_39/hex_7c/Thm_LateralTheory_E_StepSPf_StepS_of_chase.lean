-- Prove2me | Theorems.hex_39.hex_7c.Thm_LateralTheory_E_StepSPf_StepS_of_chase
-- name    : LateralTheory.E.StepSPf.StepS_of_chase
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:02:53.941487+00:00
-- url     : https://prove2.me/theorems/397c12b2-e40f-501a-80b8-dd6a346d15e4
-- title:
--   Step SPf: Step S of chase
-- statement:
--   The Step SPf construction uses the Step S of chase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramChase/StepSOfChase.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DiagramChase/StepSOfChase.lean#L5-L5

import Definitions.hex_9f.hex_6f.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase
import Definitions.hex_ff.hex_11.Def_Development_EtaleCohomology_EtaleSheaves_DiagramChase_StepSOfChase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.StepSPf

theorem LateralTheory.E.StepSPf.StepS_of_chase (hC : DiagramChase₂) : LateralTheory.E.ContStepPf.StepS := by sorry
