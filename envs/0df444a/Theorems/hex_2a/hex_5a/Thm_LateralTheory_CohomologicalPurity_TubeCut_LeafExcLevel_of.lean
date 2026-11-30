-- Prove2me | Theorems.hex_2a.hex_5a.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafExcLevel_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafExcLevel_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:37:44.977848+00:00
-- url     : https://prove2.me/theorems/2a5a41c5-7165-5117-bf04-2302a61d259f
-- title:
--   Tube Cut: Leaf Exc Level of
-- statement:
--   The Tube Cut construction uses the Leaf Exc Level of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcLevelPf.lean#L23-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcLevelPf.lean#L23-L33

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_98.hex_c8.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcLevelPf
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

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafExcLevel_of (h1 : LeafExcOfEqv) (h2 : LeafEqvOfExc) (h3 : LeafMLev) : LeafExcLevel := by sorry
