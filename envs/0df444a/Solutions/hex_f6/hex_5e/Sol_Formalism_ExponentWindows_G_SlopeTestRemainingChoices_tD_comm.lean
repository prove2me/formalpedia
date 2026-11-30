-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T22:49:39.907897+00:00
-- url     : https://prove2.me/submissions/86e453ce-41f1-49e1-99c9-f130eb13c380

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_20.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_tmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (σ τ : Ks ≃ₐ[LL] Ks) (h : ∀ x, σ (τ x) = τ (σ x)) (v : Ks ⊗[LL] D) :
    tD D σ (tD D τ v) = tD D τ (tD D σ v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul x d => rw [tD_tmul, tD_tmul, tD_tmul, tD_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
