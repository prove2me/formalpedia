-- Prove2me | Theorems.hex_30.hex_8d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigMat_eq_map
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.sigMat_eq_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:32:25.819052+00:00
-- url     : https://prove2.me/theorems/308d3775-4a59-4046-98c1-bfaa5d9d709a
-- title:
--   Witt Frame Localiser Orders: sig Mat eq map
-- statement:
--   The Witt Frame Localiser Orders construction uses the sig Mat eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L149-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L149-L152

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
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.sigMat_eq_map {f : ℕ} [Algebra (WF p f) O] {k : ℕ} (g : Matrix (Fin k) (Fin k) (WF p f)) (s : ℤ) :
    sigMat p f O g s =
      g.map (((algebraMap O (KK O)).comp (algebraMap (WF p f) O)).comp (sigPow p f s)) := by sorry
