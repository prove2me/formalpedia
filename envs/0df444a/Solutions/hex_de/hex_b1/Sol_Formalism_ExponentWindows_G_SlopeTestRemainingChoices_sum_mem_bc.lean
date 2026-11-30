-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.sum_mem_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:56:28.806795+00:00
-- url     : https://prove2.me/submissions/0229585c-ac5c-4998-81d9-44d9d192bdfd

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_b0.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.SlopeTestRemainingChoices
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (σ : Ks ≃ₐ[LL] Ks) (N : ℕ) (X : Submodule LL D) {v : Ks ⊗[LL] D}
    (hv : v ∈ X.baseChange Ks) :
    (∑ k ∈ Finset.range N, (tD D σ ^ k) v) ∈ X.baseChange Ks := by
  have hpow : ∀ k : ℕ, ∀ w ∈ X.baseChange Ks, (tD D σ ^ k) w ∈ X.baseChange Ks := by
    intro k
    induction k with
    | zero => intro w hw; rw [pow_zero]; exact hw
    | succ k ih => intro w hw; rw [pow_succ']; exact tD_mem σ X (ih w hw)
  exact Submodule.sum_mem _ fun k _ => hpow k v hv
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
