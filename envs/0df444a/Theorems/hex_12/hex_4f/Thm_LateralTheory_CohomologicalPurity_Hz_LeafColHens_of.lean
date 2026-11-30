-- Prove2me | Theorems.hex_12.hex_4f.Thm_LateralTheory_CohomologicalPurity_Hz_LeafColHens_of
-- name    : LateralTheory.CohomologicalPurity.Hz.LeafColHens_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:44:18.036597+00:00
-- url     : https://prove2.me/theorems/124f7c20-0868-5b40-a0bc-c71a7b345129
-- title:
--   Hz: Leaf Col Hens of
-- statement:
--   The Hz construction uses the Leaf Col Hens of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafColHensPf.lean#L16-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafColHensPf.lean#L16-L65

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_8b.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafColHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz

theorem LateralTheory.CohomologicalPurity.Hz.LeafColHens_of (hS : LeafStage) (hI : LeafInv) (hR : LeafRoot) : LeafColHens := by sorry
