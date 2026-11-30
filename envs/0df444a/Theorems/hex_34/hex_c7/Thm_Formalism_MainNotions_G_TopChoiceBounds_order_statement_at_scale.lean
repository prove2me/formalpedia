-- Prove2me | Theorems.hex_34.hex_c7.Thm_Formalism_MainNotions_G_TopChoiceBounds_order_statement_at_scale
-- name    : Formalism.MainNotions.G.TopChoiceBounds.order_statement_at_scale
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:03:30.312122+00:00
-- url     : https://prove2.me/theorems/34c70649-5726-4697-9a45-0a97ab1c9e59
-- title:
--   Top Choice Bounds: order statement at scale
-- statement:
--   The Top Choice Bounds construction uses the order statement at scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1670-L1761
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1670-L1761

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

theorem Formalism.MainNotions.G.TopChoiceBounds.order_statement_at_scale {D : D7} (L : SizeData₂ D) (C₄ : ℝ) (h4 : UnusedSlot33.Conclusion4 D C₄) (hN : SizeN L)
    (h1 : 8 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 3))
    (h2 : 4 * |C₄| ≤ L.sc.x ^ (19 * L.sc.eps / 300)) : CornerGLContinuity.OrdersSmallPrimeBound D L := by sorry
