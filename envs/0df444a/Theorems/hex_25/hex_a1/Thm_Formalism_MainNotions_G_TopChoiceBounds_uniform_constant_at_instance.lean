-- Prove2me | Theorems.hex_25.hex_a1.Thm_Formalism_MainNotions_G_TopChoiceBounds_uniform_constant_at_instance
-- name    : Formalism.MainNotions.G.TopChoiceBounds.uniform_constant_at_instance
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:55:22.51602+00:00
-- url     : https://prove2.me/theorems/25a1a064-1ae6-5b3e-826e-f8eb94b009a0
-- title:
--   Top Choice Bounds: uniform constant at instance
-- statement:
--   The Top Choice Bounds construction uses the uniform constant at instance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1059-L1067
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L1059-L1067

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

theorem Formalism.MainNotions.G.TopChoiceBounds.uniform_constant_at_instance (D : D7) (L : SizeData₂ D) (X : Inst D L) (hL : CornerGLContinuity.OrbitPositionsAndSizeBounds D) (hx3 : 3 ≤ L.sc.x) :
    ∃ Ce : ℝ, 0 < Ce ∧ ∀ C : ℝ, Ce ≤ C → Formalism.MainNotions.AuxBlock8.adm1 D L X C := by sorry
