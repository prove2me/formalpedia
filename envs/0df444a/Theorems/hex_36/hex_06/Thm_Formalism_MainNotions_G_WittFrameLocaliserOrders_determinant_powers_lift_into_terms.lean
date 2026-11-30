-- Prove2me | Theorems.hex_36.hex_06.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_determinant_powers_lift_into_terms
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.determinant_powers_lift_into_terms
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:55:26.612066+00:00
-- url     : https://prove2.me/theorems/3606ca9c-f6f2-523c-bb19-679ad24159d4
-- title:
--   Witt Frame Localiser Orders: determinant powers lift into terms
-- statement:
--   The Witt Frame Localiser Orders construction uses the determinant powers lift into terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1032-L1048
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1032-L1048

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.determinant_powers_lift_into_terms (Dl : ℕ → MvPolynomial (TV n' k) (KK O)) (E : ℕ) (ex : ℕ → ℕ) (hE : 1 ≤ E)
    (hex : ∀ j < Fr.J, (alpha p Fr k j : ℤ) - E ≤ ex j) {x : MvPolynomial (TV n' k) (KK O)}
    (hx : x ∈ uniformiserOrderFiltration w Fr E) :
    (∏ j ∈ Finset.range Fr.J, Dl j ^ ex j) * x ∈ AddSubmonoid.closure (lemmaOneTerms p w Fr Dl) := by sorry
