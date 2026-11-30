-- Prove2me | Theorems.hex_07.hex_c5.Thm_LateralTheory_CohomologicalPurity_offContStep_of
-- name    : LateralTheory.CohomologicalPurity.offContStep_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:43:57.662135+00:00
-- url     : https://prove2.me/theorems/07c52f42-64e5-574e-bc22-4c009e8cc8cb
-- title:
--   Cohomological Purity: off Cont Step of
-- statement:
--   The Cohomological Purity construction uses the off Cont Step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffContStepPf.lean#L48-L54

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_9f.hex_48.Def_Development_EtaleCohomology_CohomologicalPurity_OffContStepPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.offContStep_of (hL : OffContLoc) (hM : OffContMV) : OffContStep := by sorry
