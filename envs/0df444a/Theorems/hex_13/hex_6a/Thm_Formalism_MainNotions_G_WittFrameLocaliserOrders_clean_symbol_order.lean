-- Prove2me | Theorems.hex_13.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_clean_symbol_order
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.clean_symbol_order
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:34:28.934478+00:00
-- url     : https://prove2.me/theorems/136a7787-1b6d-54f5-8438-cfc62e4387a1
-- title:
--   Witt Frame Localiser Orders: clean symbol order
-- statement:
--   The Witt Frame Localiser Orders construction uses the clean symbol order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1247-L1299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1247-L1299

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.clean_symbol_order (D : Formalism.BasicNotions.D7) (h1 : SymbolOrderGeLevel D) (h2 : RawSymbolOrderRemaining D) (h3 : OrderClaimRemaining D)
    (p n' r k : ℕ) [Fact p.Prime] [NeZero n'] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra (WF p n') O] (S : UniformizedDVR p O) (hO : OHyp p n' O S) (hH : CommonHypotheses p n' r k)
    (Fr : Frames n' r) (L₁ N₁ : ℕ) (hV : Fr.Valid L₁ N₁) (Q : ℕ) (hQ : TwistBound p Fr Q)
    (g : Matrix (Fin k) (Fin k) (WF p n')) (hg : IsGLW g)
    (c' o : ℕ) (n : ℕ) (τ : Fin n → Term n' k O)
    (hτ : ∀ i, (τ i).Valid p n' S.w n' r Q g ∧ (τ i).InTops Fr ∧ o ≤ (τ i).level) :
    ∃ F : MvPolynomial (TV n' k) (KK O), InA F ∧ OnTops Fr F ∧
      InWj S.w (subst p n' O S.w n' r g F - ∑ i, (τ i).sym p n' S.w Fr hH.2.2.1 g c' ((2 * Q + 3) * c') c')
        (o + c') ∧
      ∀ g' : Matrix (Fin k) (Fin k) (WF p n'), IsGLW g' → ratPlane p n' r g' ≠ ratPlane p n' r g →
        ordGe p n' O S.w n' r g' F (o + c') := by sorry
