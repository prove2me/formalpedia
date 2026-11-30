-- Prove2me | Theorems.hex_2d.hex_3a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_mem
-- name    : Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:50:41.086591+00:00
-- url     : https://prove2.me/theorems/2d3aadb0-9342-4264-9bc4-890f618da39f
-- title:
--   Witt Frame Localiser Orders: bf LL mem
-- statement:
--   The Witt Frame Localiser Orders construction uses the bf LL mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2415-L2421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/WittFrameLocaliserOrders.lean#L2415-L2421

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
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
variable {TT r u} {J : ℕ} {B : ℤ → ℤ} (hr : 2 ≤ r) (hu : 1 ≤ u) (hMT : ∀ j, bf_MT TT r u (B j))
  (hstep : ∀ j, B j + ((6 * r + 1 : ℕ) : ℤ) * u ≤ B (j + 1))
include hr

theorem Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_mem (j x : ℤ) : x ∈ (bf_F TT r u J B).LLset j ↔
    (bf_tp TT u (B (j - 1)) (4 * r) < x ∧ x < bf_tp TT u (B j) (2 * r + 2)) ∧ posOf n' x ∈ TT := by sorry
