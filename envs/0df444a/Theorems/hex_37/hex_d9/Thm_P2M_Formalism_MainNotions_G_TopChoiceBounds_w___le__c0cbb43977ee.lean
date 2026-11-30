-- Prove2me | Theorems.hex_37.hex_d9.Thm_P2M_Formalism_MainNotions_G_TopChoiceBounds_w___le__c0cbb43977ee
-- name    : P2M_Formalism_MainNotions_G_TopChoiceBounds_w___le__c0cbb43977ee
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:03:56.36537+00:00
-- url     : https://prove2.me/theorems/37d949c9-2291-50fa-9d05-380a621467fc
-- title:
--   P2 M Formalism Main Notions G Top Choice Bounds w   le  c0cbb43977ee: P2 M Formalism Main Notions G Top Choice Bounds w   le  c0cbb43977ee
-- statement:
--   The P2 M Formalism Main Notions G Top Choice Bounds w   le  c0cbb43977ee construction uses the P2 M Formalism Main Notions G Top Choice Bounds w   le  c0cbb43977ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L4154-L4162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L4154-L4162

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_G_TopChoiceBounds_w___le__c0cbb43977ee (s : Scale) (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.b' / s.x ∧ s.b' / s.x ≤ s.b' := by sorry

alias «Formalism».«MainNotions».«G».«TopChoiceBounds».«w''_le₂» := P2M_Formalism_MainNotions_G_TopChoiceBounds_w___le__c0cbb43977ee
