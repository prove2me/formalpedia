-- Prove2me | Theorems.hex_36.hex_b9.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_exists_residue_field_factor
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.exists_residue_field_factor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:54:11.788463+00:00
-- url     : https://prove2.me/theorems/36b947dd-2d29-47b4-9e81-72ed95569aa6
-- title:
--   Witt Frame Localiser Orders: exists residue field factor
-- statement:
--   The Witt Frame Localiser Orders construction uses the exists residue field factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L413-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L413-L421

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.exists_residue_field_factor {p f : ℕ} [Fact p.Prime] {L : Type} [CommRing L] (φ : WF p f →+* L) (hφ : φ (p : WF p f) = 0) :
    ∃ ι : GaloisField p f →+* L, ∀ x, ι (WittVector.constantCoeff x) = φ x := by sorry
