-- Prove2me | Theorems.hex_0b.hex_65.Thm_Formalism_MainNotions_Inhab_thetaZero_io
-- name    : Formalism.MainNotions.Inhab.thetaZero_io
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T14:00:05.111973+00:00
-- url     : https://prove2.me/theorems/0b65f9bf-8cbd-4f56-9cd7-62541786c929
-- title:
--   Inhab: theta Zero io
-- statement:
--   The Inhab construction uses the theta Zero io property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraTheta.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraTheta.lean#L188-L191

import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_7a.hex_a1.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.BasicNotions.Examples₂ NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.Inhab.thetaZero_io (D : D7) [∀ μ j, Subsingleton (D.what₂.Mult μ j)] : (thetaZero D).TieIo := by sorry
