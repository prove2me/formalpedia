-- Prove2me | Theorems.hex_05.hex_3f.Thm_LateralTheory_CohomologicalPurity_ChartCut_LeafPick_of
-- name    : LateralTheory.CohomologicalPurity.ChartCut.LeafPick_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:59.238224+00:00
-- url     : https://prove2.me/theorems/053fd3e3-589c-4aec-9f57-9034438cd858
-- title:
--   Chart Cut: Leaf Pick of
-- statement:
--   The Chart Cut construction uses the Leaf Pick of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPickPf.lean#L19-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPickPf.lean#L19-L62

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_14.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPickPf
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

theorem LateralTheory.CohomologicalPurity.ChartCut.LeafPick_of : LeafPick := by sorry
