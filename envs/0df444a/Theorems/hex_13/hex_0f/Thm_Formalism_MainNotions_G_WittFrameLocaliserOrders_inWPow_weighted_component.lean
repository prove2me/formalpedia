-- Prove2me | Theorems.hex_13.hex_0f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_weighted_component
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_weighted_component
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:39:32.488055+00:00
-- url     : https://prove2.me/theorems/130ffffa-fa27-4647-bf71-95bb76db4d3a
-- title:
--   Witt Frame Localiser Orders: in WPow weighted component
-- statement:
--   The Witt Frame Localiser Orders construction uses the in WPow weighted component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1332-L1337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1332-L1337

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
variable {n' k : ℕ}
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.inWPow_weighted_component {w : O} (d : Fin n' → ℕ) {P : MvPolynomial (TV n' k) (KK O)} {j : ℕ} (hP : InWj w P j) :
    InWj w (weightedHomogeneousComponent (coordinatePositionWeight n' k) d P) j := by sorry
