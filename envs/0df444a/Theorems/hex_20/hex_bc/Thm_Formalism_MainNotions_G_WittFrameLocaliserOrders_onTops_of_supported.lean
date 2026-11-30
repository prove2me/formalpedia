-- Prove2me | Theorems.hex_20.hex_bc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_of_supported
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.onTops_of_supported
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:47:21.086711+00:00
-- url     : https://prove2.me/theorems/20bc6b6a-5cf3-4a76-8343-ce762a57bb6c
-- title:
--   Witt Frame Localiser Orders: on Tops of supported
-- statement:
--   The Witt Frame Localiser Orders construction uses the on Tops of supported property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3378-L3380
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3378-L3380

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.onTops_of_supported {R : Type} [CommRing R] (Fr : Frames n' r) {h : MvPolynomial (TV n' k) R}
    (hh : h ∈ supported R {v : TV n' k | v.1 ∈ Fr.TT}) : OnTops Fr h := by sorry
