-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sum_pow_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:35:17.149568+00:00
-- url     : https://prove2.me/submissions/4ac35a32-94cf-4ebc-bae4-6fd5c4d14b6c

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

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
variable {LL W : Type} [Field LL] [AddCommGroup W] [Module LL W]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (T : Module.End LL W) (N : ℕ) (hT : T ^ N = 1) (v : W) :
    T (∑ k ∈ Finset.range N, (T ^ k) v) = ∑ k ∈ Finset.range N, (T ^ k) v := by
  rw [map_sum]
  have h1 : ∀ k : ℕ, T ((T ^ k) v) = (T ^ (k + 1)) v := fun k => by rw [pow_succ']; rfl
  simp only [h1]
  have h2 := Finset.sum_range_succ' (fun k => (T ^ k) v) N
  have h3 := Finset.sum_range_succ (fun k => (T ^ k) v) N
  have h4 : (T ^ 0) v = (T ^ N) v := by rw [pow_zero, hT]
  rw [h2, h4] at h3
  exact add_right_cancel h3
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
