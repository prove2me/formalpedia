-- Prove2me | Theorems.hex_12.hex_38.Thm_LateralTheory_CohomologicalPurity_ChartCut_LeafCoord_of
-- name    : LateralTheory.CohomologicalPurity.ChartCut.LeafCoord_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:27.856444+00:00
-- url     : https://prove2.me/theorems/12388a6d-cbf2-5be0-802a-a454d149fd2a
-- title:
--   Chart Cut: Leaf Coord of
-- statement:
--   The Chart Cut construction uses the Leaf Coord of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoordPf.lean#L27-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCoordPf.lean#L27-L96

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_ca.hex_4d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoordPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut

theorem LateralTheory.CohomologicalPurity.ChartCut.LeafCoord_of (hR : LeafRank) (hP : LeafPick) (hS : LeafSpan) (hE : LeafEt) : LeafCoord := by sorry
