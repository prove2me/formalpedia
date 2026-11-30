-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_tp_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:33:21.428902+00:00
-- url     : https://prove2.me/submissions/72c19be9-065f-40fb-9b2b-be416619b885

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {b : ℤ} (h : bf_MT TT r u b) {c : ℕ} (h1 : 1 ≤ c) (h2 : c ≤ 6 * r + 1) (he : Even c) :
    (b + (c : ℤ) * u - u ≤ bf_tp TT u b c ∧ bf_tp TT u b c < b + (c : ℤ) * u ∧ posOf n' (bf_tp TT u b c) ∈ TT ∧
      Even (bf_tp TT u b c)) ∧
      ∀ y : ℤ, b + (c : ℤ) * u - u ≤ y → y < b + (c : ℤ) * u → posOf n' y ∈ TT → y = bf_tp TT u b c := by
  have hx := (h c h1 h2).2 he
  unfold bf_tp
  rw [dif_pos hx]
  exact Classical.choose_spec hx
end Formalism.MainNotions.G.WittFrameLocaliserOrders
