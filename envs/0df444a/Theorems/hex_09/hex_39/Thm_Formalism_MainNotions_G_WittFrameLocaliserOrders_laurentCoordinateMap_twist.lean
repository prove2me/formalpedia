-- Prove2me | Theorems.hex_09.hex_39.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentCoordinateMap_twist
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentCoordinateMap_twist
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:55:40.812501+00:00
-- url     : https://prove2.me/theorems/09394789-05f6-5301-83d4-3f0a30736b68
-- title:
--   Witt Frame Localiser Orders: laurent Coordinate Map twist
-- statement:
--   The Witt Frame Localiser Orders construction uses the laurent Coordinate Map twist property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5685-L5692
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5685-L5692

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
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentCoordinateMap_twist (j : Fin n) (k : ℤ) : (twistMat R0 n j k).map (laurentRingMap R0 n) = twistMat K0 n j k := by sorry
