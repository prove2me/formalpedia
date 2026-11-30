-- Prove2me | Theorems.hex_24.hex_93.Thm_LateralTheory_CohomologicalPurity_Hz_LeafSup_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafSup_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:44:05.70217+00:00
-- url     : https://prove2.me/theorems/2493f581-0584-5de3-93b6-2331af3ca54a
-- title:
--   Hz: Leaf Sup of
-- statement:
--   The Hz construction uses the Leaf Sup of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L102-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSupPf.lean#L102-L114

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.LeafSup_of : LeafSup := by sorry
