-- Prove2me | Theorems.hex_02.hex_51.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sum
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:42:42.250681+00:00
-- url     : https://prove2.me/theorems/02518d77-c7a9-58ac-8f9d-f4bcd0d12559
-- title:
--   Witt Frame Localiser Orders: in Wj sum
-- statement:
--   The Witt Frame Localiser Orders construction uses the in Wj sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L35-L41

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
variable {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {w : O}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.inWj_sum {ι : Type*} (s : Finset ι) (P : ι → MvPolynomial σ (KK O)) {j : ℕ}
    (h : ∀ i ∈ s, InWj w (P i) j) : InWj w (∑ i ∈ s, P i) j := by sorry
