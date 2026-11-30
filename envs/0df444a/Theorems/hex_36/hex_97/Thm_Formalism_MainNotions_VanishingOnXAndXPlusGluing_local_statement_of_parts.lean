-- Prove2me | Theorems.hex_36.hex_97.Thm_Formalism_MainNotions_VanishingOnXAndXPlusGluing_local_statement_of_parts
-- name    : Formalism.MainNotions.VanishingOnXAndXPlusGluing.local_statement_of_parts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:09:42.474128+00:00
-- url     : https://prove2.me/theorems/3697dd2e-f15a-5d3f-ab03-85776cddf61a
-- title:
--   Vanishing On XAnd XPlus Gluing: local statement of parts
-- statement:
--   The Vanishing On XAnd XPlus Gluing construction uses the local statement of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GluingLemmasAndTheorems.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/GluingLemmasAndTheorems.lean#L95-L98

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_93.hex_91.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CongruenceAtSplitFrobeniusHolds
import Definitions.hex_cd.hex_88.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GluingLemmasAndTheorems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.VanishingOnXAndXPlusGluing
open Formalism.BasicNotions Formalism.MainNotions.S.Lat NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.MainNotions.VanishingOnXAndXPlusGluing.local_statement_of_parts (D : D7) (h0 : GluingBaseStatement D) (h1 : IntegralityFromMetric D) (h2 : HodgeTateFromSandwich D) (hA2 : PrvA2OfGlobalModelA0Cond D) (h3 : TowerRallisLemma D)
    (hA3 : ConditionalHyperplaneRank D) (h4 : ThetaChernBoundOfLastLine D) : Stmt D ∧ SettingFromHypotheses D := by sorry
