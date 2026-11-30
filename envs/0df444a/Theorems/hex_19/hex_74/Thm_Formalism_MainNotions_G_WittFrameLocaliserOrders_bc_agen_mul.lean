-- Prove2me | Theorems.hex_19.hex_74.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_agen_mul
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_agen_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:51:26.707381+00:00
-- url     : https://prove2.me/theorems/19749e7b-03c2-464f-b73e-bf094e1ed80c
-- title:
--   Witt Frame Localiser Orders: bc agen mul
-- statement:
--   The Witt Frame Localiser Orders construction uses the bc agen mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4265-L4268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L4265-L4268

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
local notation "PP" => MvPolynomial (TV n' k) (KK O)

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bc_agen_mul : ∀ (i j : ℕ) (E E' : ℕ) (a b : PP), a ∈ bc_agen w Fr Q g i E → b ∈ bc_agen w Fr Q g j E' →
    a * b ∈ bc_agen w Fr Q g (i + j) (E + E') := by sorry
