-- Prove2me | Theorems.hex_0d.hex_2a.Thm_Formalism_MainNotions_G_TopChoiceBounds_bc_letters_card
-- name    : Formalism.MainNotions.G.TopChoiceBounds.bc_letters_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:52:19.026458+00:00
-- url     : https://prove2.me/theorems/0d2aae15-8aec-5038-a58c-fb5fcb9c0758
-- title:
--   Top Choice Bounds: bc letters card
-- statement:
--   The Top Choice Bounds construction uses the bc letters card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L518-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L518-L529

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions.CornerGLContinuity
open Finset Classical Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {n' : ℕ} [NeZero n']

theorem Formalism.MainNotions.G.TopChoiceBounds.bc_letters_card {r : ℕ} (F : Frames n' r) (G' N₁ : ℕ) (hGn : G' ≤ n')
    (hc : Formalism.G0.CondIntervals n' (F.TT.map Fin.valEmbedding) G' N₁) (j : ℤ)
    (hlen : F.fr j (r - 1) - F.fr (j - 1) 0 < G') : (F.letters j).card ≤ N₁ := by sorry
