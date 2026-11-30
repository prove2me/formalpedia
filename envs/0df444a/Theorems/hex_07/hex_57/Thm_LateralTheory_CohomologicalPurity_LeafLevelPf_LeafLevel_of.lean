-- Prove2me | Theorems.hex_07.hex_57.Thm_LateralTheory_CohomologicalPurity_LeafLevelPf_LeafLevel_of
-- name    : LateralTheory.CohomologicalPurity.LeafLevelPf.LeafLevel_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:41:30.768608+00:00
-- url     : https://prove2.me/theorems/07578fb6-cd41-51b3-b431-19cec42035de
-- title:
--   Leaf Level Pf: Leaf Level of
-- statement:
--   The Leaf Level Pf construction uses the Leaf Level of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafLevelPf.lean#L48-L52

import Definitions.hex_a9.hex_41.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTubeCut
import Definitions.hex_21.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLevelPf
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafLevelPf
open LateralTheory.CohomologicalPurity.TubeCut
variable {J : Type} [SmallCategory J]

theorem LateralTheory.CohomologicalPurity.LeafLevelPf.LeafLevel_of : LeafLevel := by sorry
