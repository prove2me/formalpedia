-- Prove2me | Theorems.hex_24.hex_f2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_pow_add_mul_mem_span_sup
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.pow_add_mul_mem_span_sup
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:56:30.290301+00:00
-- url     : https://prove2.me/theorems/24f213b9-fcae-5076-bb7f-35da67c94977
-- title:
--   Witt Frame Localiser Orders: pow add mul mem span sup
-- statement:
--   The Witt Frame Localiser Orders construction uses the pow add mul mem span sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5219-L5223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5219-L5223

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.pow_add_mul_mem_span_sup {O : Type} [CommRing O] {n' k : ℕ} (Dp h : MvPolynomial (TV n' k) O) (p P n c : ℕ)
    (hP : 1 ≤ P) :
    (Dp ^ P + (p : MvPolynomial (TV n' k) O) * h) ^ n ∈
      Ideal.span {Dp ^ (n - c)} ⊔ Ideal.span {(p : MvPolynomial (TV n' k) O) ^ c} := by sorry
