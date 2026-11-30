-- Prove2me | Theorems.hex_2a.hex_ae.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_top_iff
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_top_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:47.174134+00:00
-- url     : https://prove2.me/theorems/2aae0943-d1b5-5475-a02e-8ee069f3807f
-- title:
--   Witt Frame Localiser Orders: bf top iff
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2690-L2703
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2690-L2703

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
variable {n' : ℕ} [NeZero n']

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_top_iff (TT : Finset (Fin n')) (y q : ℤ) (z : ℕ) (hy : y = (n' : ℤ) * q + z) (hz : z < n') :
    posOf n' y ∈ TT ↔ z ∈ TT.map Fin.valEmbedding := by sorry
