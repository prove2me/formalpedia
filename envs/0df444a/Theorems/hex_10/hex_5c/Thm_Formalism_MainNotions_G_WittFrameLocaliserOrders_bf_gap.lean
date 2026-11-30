-- Prove2me | Theorems.hex_10.hex_5c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_gap
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_gap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:01:41.09728+00:00
-- url     : https://prove2.me/theorems/105cde7c-a5e9-464f-8bec-36c6397487e0
-- title:
--   Witt Frame Localiser Orders: bf gap
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2349-L2362
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2349-L2362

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_gap {b : ℤ} (h : bf_MT TT r u b) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ 6 * r + 1) (he : Even c) {y : ℤ}
    (hy : posOf n' y ∈ TT) (hlt : y < bf_tp TT u b c) : y + u < bf_tp TT u b c := by sorry
