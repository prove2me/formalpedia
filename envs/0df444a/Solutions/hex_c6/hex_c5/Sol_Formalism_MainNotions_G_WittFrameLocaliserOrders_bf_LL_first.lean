-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_LL_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:25.104582+00:00
-- url     : https://prove2.me/submissions/bde8d5e4-b7be-4ccb-b085-111c60117133

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_cb.hex_33.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_spec
import Theorems.hex_8a.hex_6c.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_cu
import Theorems.hex_56.hex_63.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_lt
import Theorems.hex_0f.hex_d0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_u_le
import Theorems.hex_2d.hex_3a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_LL_mem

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
include hr hMT hstep
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (j : ℤ) {k : ℕ} (hk : k < r) :
    bf_tp TT u (B (j - 1)) (4 * r + 2 + 2 * k) ∈ (bf_F TT r u J B).LLset j := by
  rw [bf_LL_mem hr]
  have hs := hstep (j - 1)
  rw [sub_add_cancel] at hs
  have A := bf_tp_spec TT r u (hMT (j - 1)) (c := 4 * r + 2 + 2 * k) (by omega) (by omega) ⟨2 * r + 1 + k, by ring⟩
  have Bq := bf_tp_spec TT r u (hMT j) (c := 2 * r + 2) (by omega) (by omega) ⟨r + 1, by ring⟩
  refine ⟨⟨bf_tp_lt TT r u (hMT (j - 1)) (by omega) (by omega) ⟨2 * r, by ring⟩ ⟨2 * r + 1 + k, by ring⟩ (by omega),
    ?_⟩, A.1.2.2.1⟩
  have h1 := bf_cu (show 4 * r + 2 + 2 * k ≤ 6 * r + 1 by omega) u
  have h2 := bf_u_le (show 1 ≤ 2 * r + 2 by omega) u
  linarith [A.1.2.1, Bq.1.1]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
