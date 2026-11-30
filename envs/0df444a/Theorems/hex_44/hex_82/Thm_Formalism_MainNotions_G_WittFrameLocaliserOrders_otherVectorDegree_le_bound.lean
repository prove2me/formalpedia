-- Prove2me | Theorems.hex_44.hex_82.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_otherVectorDegree_le_bound
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.otherVectorDegree_le_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:02:43.883826+00:00
-- url     : https://prove2.me/theorems/448215e1-2236-5224-8ef7-02f9dc77f5c4
-- title:
--   Witt Frame Localiser Orders: other Vector Degree le bound
-- statement:
--   The Witt Frame Localiser Orders construction uses the other Vector Degree le bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4799-L4820
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4799-L4820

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.otherVectorDegree_le_bound {O : Type} [CommRing O] {σN : Type} {M r : ℕ} (LL : Letters (Fin M)) (S : Set (Fin M))
    (A : Fin r → Fin M) (G : MvPolynomial (Fin M × Fin r) (MvPolynomial σN O)) (m : Fin M × Fin r →₀ ℕ)
    (hm : m ∈ G.support) :
    otherVectorDegree LL S A (fun i => multideg m i) ≤ Bprime LL S A G := by sorry
