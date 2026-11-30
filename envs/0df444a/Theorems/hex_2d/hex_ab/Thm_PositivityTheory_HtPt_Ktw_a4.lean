-- Prove2me | Theorems.hex_2d.hex_ab.Thm_PositivityTheory_HtPt_Ktw_a4
-- name    : PositivityTheory.HtPt.Ktw.a4
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:23:53.250894+00:00
-- url     : https://prove2.me/theorems/2dab7c93-c81e-5d98-84da-22aeb1bc6923
-- title:
--   Ktw: a4
-- statement:
--   The Ktw construction uses the a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Imports.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/Imports.lean#L31-L34

import Mathlib
import Definitions.hex_e9.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisAltMore
import Definitions.hex_57.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PGradedCech
import Definitions.hex_cb.hex_3a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVanishingCechResidue
import Definitions.hex_d2.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PTildeVanish
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_72.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PExtension
import Definitions.hex_35.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PIdealTwistFamily
import Definitions.hex_77.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PRestrLenRestrict
import Definitions.hex_c1.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRestrictQuotX
import Definitions.hex_2a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PInterNumRestrict
import Definitions.hex_0a.hex_c4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ktw

theorem PositivityTheory.HtPt.Ktw.a4 :
    GroundTheory.Heights₂.Heights.Kleiman.RestrLenRestrict.Statement.{0, 0} := by sorry
