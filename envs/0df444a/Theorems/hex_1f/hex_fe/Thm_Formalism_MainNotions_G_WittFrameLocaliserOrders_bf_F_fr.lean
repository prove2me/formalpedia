-- Prove2me | Theorems.hex_1f.hex_fe.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_F_fr
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_F_fr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:50:05.574817+00:00
-- url     : https://prove2.me/theorems/1ffedbf0-54a8-4323-b487-7afe09841da4
-- title:
--   Witt Frame Localiser Orders: bf F fr
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf F fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2408-L2409
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2408-L2409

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_F_fr (J : ℕ) (B : ℤ → ℤ) (j : ℤ) {i : ℕ} (hi : i < r) :
    (bf_F TT r u J B).fr j i = bf_tp TT u (B j) (2 * r + 2 + 2 * i) := by sorry
