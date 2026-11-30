-- Prove2me | Theorems.hex_0f.hex_d0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_u_le
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_u_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:48:35.148488+00:00
-- url     : https://prove2.me/theorems/0fd0bf98-9fc7-41e0-81f3-b30b370b0258
-- title:
--   Witt Frame Localiser Orders: bf u le
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf u le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2387-L2389
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2387-L2389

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_u_le {c : ℕ} (h : 1 ≤ c) (u : ℕ) : (u : ℤ) ≤ (c : ℤ) * u := by sorry
