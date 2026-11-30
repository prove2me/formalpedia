-- Prove2me | Theorems.hex_1d.hex_2e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_symbol_valuation_margin
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.symbol_valuation_margin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:31.041084+00:00
-- url     : https://prove2.me/theorems/1d2ec14a-967e-4ef1-a336-67dc4f3a5cfc
-- title:
--   Witt Frame Localiser Orders: symbol valuation margin
-- statement:
--   The Witt Frame Localiser Orders construction uses the symbol valuation margin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5145-L5150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L5145-L5150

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.symbol_valuation_margin {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (j x : ℤ)
    (B' ms val : ℝ) (h0 : 0 ≤ Bo p Fr deg j x) (hB' : B' ≤ Bo p Fr deg j x / 80)
    (hsl : (sl p Fr deg Y k j x : ℝ) ≤ Bo p Fr deg j x / 100) (hms : ms ≤ (sl p Fr deg Y k j x : ℝ))
    (hval : Bo p Fr deg j x / 2 - sl p Fr deg Y k j x ≤ val) :
    Bo p Fr deg j x / 4 + ms ≤ val - B' ∧ ms ≤ Bo p Fr deg j x / 4 := by sorry
