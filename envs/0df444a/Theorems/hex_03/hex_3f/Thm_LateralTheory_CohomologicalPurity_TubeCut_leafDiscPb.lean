-- Prove2me | Theorems.hex_03.hex_3f.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafDiscPb
-- name    : LateralTheory.CohomologicalPurity.TubeCut.leafDiscPb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:37:33.601869+00:00
-- url     : https://prove2.me/theorems/033fa969-66ca-5c71-8f45-2d1c8072ba83
-- title:
--   Tube Cut: leaf Disc Pb
-- statement:
--   The Tube Cut construction uses the leaf Disc Pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L29-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFstHocPf.lean#L29-L29

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_d4.hex_84.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFstHocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.leafDiscPb : LeafDiscPb := by sorry
