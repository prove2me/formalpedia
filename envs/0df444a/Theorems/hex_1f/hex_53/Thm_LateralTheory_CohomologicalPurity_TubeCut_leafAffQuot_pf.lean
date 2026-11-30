-- Prove2me | Theorems.hex_1f.hex_53.Thm_LateralTheory_CohomologicalPurity_TubeCut_leafAffQuot_pf
-- name    : LateralTheory.CohomologicalPurity.TubeCut.leafAffQuot_pf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:21.533354+00:00
-- url     : https://prove2.me/theorems/1f536e9f-27db-5bc0-ad82-27c64ff414cf
-- title:
--   Tube Cut: leaf Aff Quot pf
-- statement:
--   The Tube Cut construction uses the leaf Aff Quot pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPfQuot.lean#L32-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPrdAffPfQuot.lean#L32-L46

import Definitions.hex_1d.hex_34.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPf
import Definitions.hex_55.hex_95.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPrdAffPfQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.leafAffQuot_pf : LeafAffQuot := by sorry
