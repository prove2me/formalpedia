-- Prove2me | Theorems.hex_1f.hex_f5.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_glCoordMap_algebraMap_eq
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.glCoordMap_algebraMap_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T07:45:47.514047+00:00
-- url     : https://prove2.me/theorems/1ff5e702-61ab-441e-9810-5788b757d673
-- title:
--   Witt Frame Localiser Orders: gl Coord Map algebra Map eq
-- statement:
--   The Witt Frame Localiser Orders construction uses the gl Coord Map algebra Map eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5610-L5612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5610-L5612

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
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.glCoordMap_algebraMap_eq (a : MvPolynomial (Fin n × Fin n) R0) :
    glCoordRingMap R0 n (algebraMap _ (GLCoord R0 n) a) = algebraMap _ (GLCoord K0 n) (polyRingMap R0 n a) := by sorry
