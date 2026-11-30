-- Prove2me | Theorems.hex_14.hex_01.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_swapColumn_image_mem
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.swapColumn_image_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:41.053333+00:00
-- url     : https://prove2.me/theorems/14011d30-53ac-56e9-aa58-d05bd4d3ba5d
-- title:
--   Witt Frame Localiser Orders: swap Column image mem
-- statement:
--   The Witt Frame Localiser Orders construction uses the swap Column image mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L350-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L350-L368

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.swapColumn_image_mem {r k : ℕ} (hrk : r ≤ k) (i : Fin r) (c : Fin k) (hc : r ≤ c.val) :
    univ.image (Formalism.CountingSumsFrames.swapCol r k hrk i c) ∈ II r k := by sorry
