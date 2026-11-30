-- Prove2me | Theorems.hex_26.hex_16.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafPbSum_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafPbSum_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:45:00.177732+00:00
-- url     : https://prove2.me/theorems/26168e88-4b04-5142-8548-8be62833e8c1
-- title:
--   Tube Cut: Leaf Pb Sum of
-- statement:
--   The Tube Cut construction uses the Leaf Pb Sum of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L63-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPbSumPfR.lean#L63-L82

import Definitions.hex_46.hex_fc.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsSumPfR
import Definitions.hex_9a.hex_64.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPbSumPfR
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
open PbSumPf

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafPbSum_of : LeafPbSum := by sorry
