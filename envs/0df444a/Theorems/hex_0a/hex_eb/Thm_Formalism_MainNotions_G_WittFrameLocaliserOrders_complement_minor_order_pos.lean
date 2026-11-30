-- Prove2me | Theorems.hex_0a.hex_eb.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_complement_minor_order_pos
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.complement_minor_order_pos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:09.882455+00:00
-- url     : https://prove2.me/theorems/0aeb2f16-dd79-4eaa-9d35-f1691903e27d
-- title:
--   Witt Frame Localiser Orders: complement minor order pos
-- statement:
--   The Witt Frame Localiser Orders construction uses the complement minor order pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L982-L1022
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L982-L1022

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
  (w : O) {Fr : Frames n' r} {L₁ N₁ : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.complement_minor_order_pos (hV : Fr.Valid L₁ N₁) (hn : Even n') (hr : 1 ≤ r)
    {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (j : ℤ) {I : Finset (Fin k)} (hI : I ∈ II r k) :
    subst p n' O w n' r g (minorI p n' O Fr g j I) ∈ uniformiserOrderFiltration (k := k) w Fr 1 := by sorry
