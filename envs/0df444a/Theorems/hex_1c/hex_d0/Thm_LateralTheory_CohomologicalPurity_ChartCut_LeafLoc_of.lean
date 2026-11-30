-- Prove2me | Theorems.hex_1c.hex_d0.Thm_LateralTheory_CohomologicalPurity_ChartCut_LeafLoc_of
-- name    : LateralTheory.CohomologicalPurity.ChartCut.LeafLoc_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:46.30074+00:00
-- url     : https://prove2.me/theorems/1cd0126b-93f8-4326-8899-676cc7c60ad8
-- title:
--   Chart Cut: Leaf Loc of
-- statement:
--   The Chart Cut construction uses the Leaf Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocPf.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLocPf.lean#L8-L36

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_30.hex_ae.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut

theorem LateralTheory.CohomologicalPurity.ChartCut.LeafLoc_of : LeafLoc := by sorry
