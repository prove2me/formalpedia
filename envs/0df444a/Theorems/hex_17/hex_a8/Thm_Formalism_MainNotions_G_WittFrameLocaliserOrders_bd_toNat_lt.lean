-- Prove2me | Theorems.hex_17.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bd_toNat_lt
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_toNat_lt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:48:20.606555+00:00
-- url     : https://prove2.me/theorems/17a836a7-848c-4af9-811e-8efadf1dbccd
-- title:
--   Witt Frame Localiser Orders: bd to Nat lt
-- statement:
--   The Witt Frame Localiser Orders construction uses the bd to Nat lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1927-L1931
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L1927-L1931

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

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_toNat_lt {n' : ℕ} [NeZero n'] (y : ℤ) : (y % (n' : ℤ)).toNat < n' := by sorry
