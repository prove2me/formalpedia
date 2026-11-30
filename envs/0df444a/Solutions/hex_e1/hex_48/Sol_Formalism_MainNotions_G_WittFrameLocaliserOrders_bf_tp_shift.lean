-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_tp_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:44:16.390153+00:00
-- url     : https://prove2.me/submissions/b54c681d-8c21-4007-b655-61c86b27fbce

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec
import Theorems.hex_c3.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_posOf_add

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {b : ℤ} (h : bf_MT TT r u b) (h' : bf_MT TT r u (b + n')) {c : ℕ} (h1 : 1 ≤ c)
    (h2 : c ≤ 6 * r + 1) (he : Even c) : bf_tp TT u (b + n') c = bf_tp TT u b c + n' := by
  obtain ⟨⟨lo, hi, ht, _⟩, _⟩ := bf_tp_spec TT r u h h1 h2 he
  exact ((bf_tp_spec TT r u h' h1 h2 he).2 (bf_tp TT u b c + n') (by linarith) (by linarith)
    (by rw [bf_posOf_add]; exact ht)).symm
end Formalism.MainNotions.G.WittFrameLocaliserOrders
