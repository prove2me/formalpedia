-- Prove2me | Theorems.hex_17.hex_e7.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sum_ite_lt_castLE
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.sum_ite_lt_castLE
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:56:41.44025+00:00
-- url     : https://prove2.me/theorems/17e718a0-ca34-5e9a-9e5d-13787d32def9
-- title:
--   Witt Frame Localiser Orders: sum ite lt cast LE
-- statement:
--   The Witt Frame Localiser Orders construction uses the sum ite lt cast LE property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3044-L3049
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3044-L3049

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.sum_ite_lt_castLE {M : Type*} [AddCommMonoid M] (r k : ℕ) (h : r ≤ k) (f : Fin k → M) :
    ∑ c, (if c.val < r then f c else 0) = ∑ a : Fin r, f (Fin.castLE h a) := by sorry
