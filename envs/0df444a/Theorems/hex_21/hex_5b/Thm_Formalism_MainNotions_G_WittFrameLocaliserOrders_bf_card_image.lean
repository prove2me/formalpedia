-- Prove2me | Theorems.hex_21.hex_5b.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_card_image
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_card_image
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:00:42.815294+00:00
-- url     : https://prove2.me/theorems/215b95e2-1728-5503-8c74-0269a7d3db95
-- title:
--   Witt Frame Localiser Orders: bf card image
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf card image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2364-L2379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2364-L2379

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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_card_image {b : ℤ} (h : bf_MT TT r u b) (c0 m : ℕ) (he : Even c0) (h1 : 1 ≤ c0)
    (hm : ∀ k < m, c0 + 2 * k ≤ 6 * r + 1) :
    ((range m).image fun k => bf_tp TT u b (c0 + 2 * k)).card = m := by sorry
