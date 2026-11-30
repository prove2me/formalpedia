-- Prove2me | Theorems.hex_3b.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_X_odd
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_X_odd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T07:32:28.740906+00:00
-- url     : https://prove2.me/theorems/3be86bec-69a9-4640-9c53-7a7dc4064535
-- title:
--   Witt Frame Localiser Orders: subst X odd
-- statement:
--   The Witt Frame Localiser Orders construction uses the subst X odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L199-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L199-L206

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
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_X_odd (w : O) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p n')) (s : Fin n') (hs : ¬ Even s.val)
    (c : Fin k) : subst p n' O w n' r g (X (s, c)) =
      ∑ b : Fin k, newVar w r (s, b) * C (sigMat p n' O g (s.val : ℤ) c b) := by sorry
