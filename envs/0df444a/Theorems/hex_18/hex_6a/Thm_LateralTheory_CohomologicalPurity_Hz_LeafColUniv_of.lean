-- Prove2me | Theorems.hex_18.hex_6a.Thm_LateralTheory_CohomologicalPurity_Hz_LeafColUniv_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafColUniv_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:44:44.136821+00:00
-- url     : https://prove2.me/theorems/186acf4c-0458-598d-86e8-6c52890dc9b0
-- title:
--   Hz: Leaf Col Univ of
-- statement:
--   The Hz construction uses the Leaf Col Univ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafColUnivPf.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafColUnivPf.lean#L8-L34

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_6a.hex_4d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafColUnivPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.LeafColUniv_of : LeafColUniv := by sorry
