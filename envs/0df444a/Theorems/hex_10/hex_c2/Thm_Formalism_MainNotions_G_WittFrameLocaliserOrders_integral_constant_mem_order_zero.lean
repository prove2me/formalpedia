-- Prove2me | Theorems.hex_10.hex_c2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_integral_constant_mem_order_zero
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.integral_constant_mem_order_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:46:10.585511+00:00
-- url     : https://prove2.me/theorems/10c20134-67eb-4a66-a444-c447ca1c466f
-- title:
--   Witt Frame Localiser Orders: integral constant mem order zero
-- statement:
--   The Witt Frame Localiser Orders construction uses the integral constant mem order zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L77-L79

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
variable {O : Type*} [CommRing O] [IsDomain O] {σ : Type*} {w : O}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.integral_constant_mem_order_zero (c : O) : InWj w (C (algebraMap O (KK O) c) : MvPolynomial σ (KK O)) 0 := by sorry
