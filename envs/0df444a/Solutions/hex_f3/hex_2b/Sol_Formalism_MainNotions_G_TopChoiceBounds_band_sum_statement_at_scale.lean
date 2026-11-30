-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.band_sum_statement_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:11:55.653452+00:00
-- url     : https://prove2.me/submissions/baaf7d7a-f7f9-445b-8d80-9317461aaac7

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
import Theorems.hex_ab.hex_b1.Thm_Formalism_MainNotions_G_TopChoiceBounds_prime_power_band_sum_at_scale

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
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {D : D7} (L : SizeData₂ D) (K : Consts) (hle : rho D K L.sc ≤ rhoB D K L.sc)
    (hρ : rhoB D K L.sc ≤ L.sc.x ^ (-2 : ℝ)) (hK : SizeK L)
    (h2 : 2 ≤ L.sc.x) (h12 : 12 ≤ L.sc.x ^ (1 - 2 * L.sc.eps / 3)) : CornerGLContinuity.OrdersLargePrimeBound D L K :=
  ⟨le_trans hle hρ, prime_power_band_sum_at_scale L (rho D K L.sc) (le_trans hle hρ) hK h2 h12 _ (fun _ hp => hp), hle, hρ,
    prime_power_band_sum_at_scale L (rhoB D K L.sc) hρ hK h2 h12 _ (fun _ hp => hp)⟩
end Formalism.MainNotions.G.TopChoiceBounds
