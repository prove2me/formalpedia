-- Prove2me | Theorems.hex_40.hex_ef.Thm_GlobalTheory_LogCris_one_node_ne_zero
-- name    : GlobalTheory.LogCris.one_node_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:01:07.646444+00:00
-- url     : https://prove2.me/theorems/40efd189-4d48-5f30-87e2-6985a70dcbf9
-- title:
--   Log Cris: one node ne zero
-- statement:
--   The Log Cris construction uses the one node ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NegOnePowBoundaryTermsCancel.lean#L419-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/NegOnePowBoundaryTermsCancel.lean#L419-L420

import Mathlib
import Definitions.hex_a2.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsDPMorphismBot
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe v u v' u'
open GlobalTheory GlobalTheory.LogCris
variable {b : Base} (L : b.Fun)
variable {L}

theorem GlobalTheory.LogCris.one_node_ne_zero : (one Ex.nodeL : H Ex.nodeL 0) ≠ 0 := by sorry
