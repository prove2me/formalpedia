-- Prove2me | Theorems.hex_02.hex_38.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_homogeneous_component_mem
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.homogeneous_component_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:47:57.230086+00:00
-- url     : https://prove2.me/theorems/0238beff-a829-4af3-a560-4cf1952139b2
-- title:
--   Witt Frame Localiser Orders: homogeneous component mem
-- statement:
--   The Witt Frame Localiser Orders construction uses the homogeneous component mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4829-L4843
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4829-L4843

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.homogeneous_component_mem {R : Type} [CommRing R] {ι : Type} {n : ℕ} (d : ι → ℕ) (G : MvPolynomial (ι × Fin n) R) :
    multidegreeComponent d G ∈ Pol R n d := by sorry
