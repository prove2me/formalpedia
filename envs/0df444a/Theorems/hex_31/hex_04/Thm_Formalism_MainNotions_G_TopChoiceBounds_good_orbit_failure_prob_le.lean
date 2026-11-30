-- Prove2me | Theorems.hex_31.hex_04.Thm_Formalism_MainNotions_G_TopChoiceBounds_good_orbit_failure_prob_le
-- name    : Formalism.MainNotions.G.TopChoiceBounds.good_orbit_failure_prob_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:52:02.075634+00:00
-- url     : https://prove2.me/theorems/3104fca0-cb04-5683-9af0-4fe47fa36e3d
-- title:
--   Top Choice Bounds: good orbit failure prob le
-- statement:
--   The Top Choice Bounds construction uses the good orbit failure prob le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2535-L2564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TopChoiceBounds.lean#L2535-L2564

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
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0 Formalism.G0.TopsChoiceProbabilityLemmas Formalism.G0.TopsConditionalProbabilityWindows

theorem Formalism.MainNotions.G.TopChoiceBounds.good_orbit_failure_prob_le (n : ℕ) (δ : ℝ) (L₂ K r u M₀ G' N₁ i₀ : ℕ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (hu : 1 ≤ u)
    (hn : (M₀ + 1) * ((6 * r + 1) * u) ≤ n) (hi : i₀ < n) :
    condProbAt n δ i₀ (fun T => ¬ GoodOrbitIntervalTileCondition n T L₂ K r u M₀ G' N₁) ≤
      L₂ * (L₂.choose K : ℝ) * δ ^ K + n * (L₂.choose (K + 1) : ℝ) * δ ^ (K + 1) +
      n * (1 - markedBound δ r u) ^ M₀ + n * binUpper G' δ (N₁ - 1) := by sorry
