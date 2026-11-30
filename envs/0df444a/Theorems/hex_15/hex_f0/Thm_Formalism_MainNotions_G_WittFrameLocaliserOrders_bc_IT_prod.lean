-- Prove2me | Theorems.hex_15.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_IT_prod
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_IT_prod
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:52:30.698551+00:00
-- url     : https://prove2.me/theorems/15f0f59e-8691-439e-a38e-71c37af6b0a6
-- title:
--   Witt Frame Localiser Orders: bc IT prod
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc IT prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4186-L4192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4186-L4192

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
  (w : O) (Fr : Frames n' r) (Q : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n'))
variable {w Fr Q g}
variable (Fr)
variable {Fr}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_IT_prod {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial (TV n' k) (KK O)) (h : ∀ t ∈ s, bc_IT Fr (f t)) :
    bc_IT Fr (∏ t ∈ s, f t) := by sorry
