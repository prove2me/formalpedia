-- Prove2me | Theorems.hex_46.hex_00.Thm_PositivityTheory_HtPt_Kra_snapperHyperplane
-- name    : PositivityTheory.HtPt.Kra.snapperHyperplane
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:55:19.91263+00:00
-- url     : https://prove2.me/theorems/460094f9-e253-597d-913f-d8d06cfd38a5
-- title:
--   Kra: snapper Hyperplane
-- statement:
--   The Kra construction uses the snapper Hyperplane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/SnapperHyperplane.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/SnapperHyperplane.lean#L20-L21

import Mathlib
import Definitions.hex_22.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PMixedTwistShift
import Definitions.hex_28.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplane
import Definitions.hex_6c.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperQuotDevissageX
import Definitions.hex_ed.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperHyperplaneMid
import Definitions.hex_82.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSnapperSectionX
import Definitions.hex_5a.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSnapperDiffPoly
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrLenEuler
import Definitions.hex_bf.hex_0f.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSubsetDiffConst
import Definitions.hex_62.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumEventual
import Definitions.hex_2f.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterSumTopVanish
import Definitions.hex_41.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PInterNumAdditive
import Definitions.hex_06.hex_5a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SnapperHyperplane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Kra
open GroundTheory.Heights₂.Heights.Kleiman
universe u w

theorem PositivityTheory.HtPt.Kra.snapperHyperplane : SnapperHyperplane.Statement.{u, w} := by sorry
