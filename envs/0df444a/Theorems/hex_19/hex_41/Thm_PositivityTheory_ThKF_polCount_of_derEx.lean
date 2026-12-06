-- Prove2me | Theorems.hex_19.hex_41.Thm_PositivityTheory_ThKF_polCount_of_derEx
-- name    : PositivityTheory.ThKF.polCount_of_derEx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:27:27.997346+00:00
-- url     : https://prove2.me/theorems/19415b44-6a5b-5400-a07b-87a47e298da4
-- title:
--   Th KF: pol Count of der Ex
-- statement:
--   The Th KF construction uses the pol Count of der Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/PolCountFinal.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/CartanFactorisation/PolCountFinal.lean#L6-L7

import Definitions.hex_f7.hex_7a.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCount
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Definitions.hex_bb.hex_2b.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_PolCountFinal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThKF

theorem PositivityTheory.ThKF.polCount_of_derEx (h : GlobalTheory.RealLift.DerEx) : PolCount := by sorry
