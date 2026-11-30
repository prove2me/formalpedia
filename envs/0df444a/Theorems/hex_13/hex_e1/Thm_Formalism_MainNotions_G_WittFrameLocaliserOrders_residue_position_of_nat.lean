-- Prove2me | Theorems.hex_13.hex_e1.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_residue_position_of_nat
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_position_of_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:55:52.171354+00:00
-- url     : https://prove2.me/theorems/13e179e8-d584-54b7-b510-9fd948f97f15
-- title:
--   Witt Frame Localiser Orders: residue position of nat
-- statement:
--   The Witt Frame Localiser Orders construction uses the residue position of nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3071-L3075
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L3071-L3075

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
variable {n' : ℕ} [NeZero n']

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.residue_position_of_nat (s : Fin n') : posOf n' (s.val : ℤ) = s := by sorry
