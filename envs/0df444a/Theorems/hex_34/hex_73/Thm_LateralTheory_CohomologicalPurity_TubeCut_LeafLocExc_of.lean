-- Prove2me | Theorems.hex_34.hex_73.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafLocExc_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafLocExc_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:41:50.333908+00:00
-- url     : https://prove2.me/theorems/347353a5-97c9-574c-9168-b9067cfdde67
-- title:
--   Tube Cut: Leaf Loc Exc of
-- statement:
--   The Tube Cut construction uses the Leaf Loc Exc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocExcPf.lean#L69-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocExcPf.lean#L69-L91

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_5c.hex_26.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocExcPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafLocExc_of (bd : LeafBd) : LeafLocExc := by sorry
