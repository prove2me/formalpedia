-- Prove2me | Theorems.hex_10.hex_64.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sum_ite_first_columns
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.sum_ite_first_columns
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:37:21.581882+00:00
-- url     : https://prove2.me/theorems/106493b4-f9b0-5ab7-bff6-0ad1725f3d16
-- title:
--   Witt Frame Localiser Orders: sum ite first columns
-- statement:
--   The Witt Frame Localiser Orders construction uses the sum ite first columns property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L458-L465
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L458-L465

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.sum_ite_first_columns {M : Type} [AddCommMonoid M] {r k : ℕ} (hrk : r ≤ k) (F : Fin k → M) :
    ∑ b' : Fin k, (if r ≤ b'.val then 0 else F b') = ∑ i : Fin r, F (Fin.castLE hrk i) := by sorry
