-- Prove2me | Theorems.hex_28.hex_6f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_eq_sum_multidegree_components
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.eq_sum_multidegree_components
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:45:56.143039+00:00
-- url     : https://prove2.me/theorems/286fcaf9-3de0-44c8-888c-83b4b27ef5ac
-- title:
--   Witt Frame Localiser Orders: eq sum multidegree components
-- statement:
--   The Witt Frame Localiser Orders construction uses the eq sum multidegree components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4822-L4827
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4822-L4827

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.eq_sum_multidegree_components {R : Type} [CommRing R] {ι : Type} {n : ℕ} (G : MvPolynomial (ι × Fin n) R) :
    G = ∑ d ∈ G.support.image (fun m => fun i => multideg m i), multidegreeComponent d G := by sorry
