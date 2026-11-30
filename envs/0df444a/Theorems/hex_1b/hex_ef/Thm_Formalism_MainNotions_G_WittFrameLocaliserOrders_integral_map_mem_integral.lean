-- Prove2me | Theorems.hex_1b.hex_ef.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_integral_map_mem_integral
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.integral_map_mem_integral
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:35:51.161241+00:00
-- url     : https://prove2.me/theorems/1bef5eba-f47d-597a-b0cd-4d5e72a3d06d
-- title:
--   Witt Frame Localiser Orders: integral map mem integral
-- statement:
--   The Witt Frame Localiser Orders construction uses the integral map mem integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3119-L3120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3119-L3120

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.integral_map_mem_integral {O : Type} [CommRing O] [IsDomain O] (P : MvPolynomial (TV n' k) O) :
    InA (MvPolynomial.map (algebraMap O (KK O)) P) := by sorry
