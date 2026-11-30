-- Prove2me | Theorems.hex_46.hex_51.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_newVar
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_newVar
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:54:51.280133+00:00
-- url     : https://prove2.me/theorems/4651b285-0c88-5681-9027-da2a39f30e55
-- title:
--   Witt Frame Localiser Orders: bx Gr new Var
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx Gr new Var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3989-L4000
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3989-L4000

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
variable {O : Type} [CommRing O] [IsDomain O] {n' k : ℕ}
variable {w : O} {r : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_newVar (v : TV n' k) : bx_Gr w r (newVar w r v) := by sorry
