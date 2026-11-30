-- Prove2me | Theorems.hex_09.hex_9e.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafRelLev_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafRelLev_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:36.225926+00:00
-- url     : https://prove2.me/theorems/099eb86d-27aa-59b9-ac98-fbe3f369768d
-- title:
--   Tube Cut: Leaf Rel Lev of
-- statement:
--   The Tube Cut construction uses the Leaf Rel Lev of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRelLevPfX.lean#L92-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafRelLevPfX.lean#L92-L116

import Definitions.hex_84.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelHocPfX
import Definitions.hex_63.hex_9e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRelLevPfX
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafRelLev_of : LeafRelLev := by sorry
