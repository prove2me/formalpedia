-- Prove2me | Theorems.hex_42.hex_6e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_normDeg_single
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_normDeg_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:54:49.377793+00:00
-- url     : https://prove2.me/theorems/426e5806-8c8e-5c70-8316-4ed88165a10d
-- title:
--   Witt Frame Localiser Orders: bx norm Deg single
-- statement:
--   The Witt Frame Localiser Orders construction uses the bx norm Deg single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3946-L3948
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3946-L3948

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_normDeg_single (r : ℕ) (v : TV n' k) : normDeg r (Finsupp.single v 1) = if IsNormal r v then 1 else 0 := by sorry
