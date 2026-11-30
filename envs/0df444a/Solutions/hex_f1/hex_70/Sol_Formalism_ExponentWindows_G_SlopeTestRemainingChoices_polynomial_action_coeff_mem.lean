-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.polynomial_action_coeff_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:50.856575+00:00
-- url     : https://prove2.me/submissions/7011f01b-1731-420d-83f0-6aaaaacbf839

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_f2.hex_cf.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_projectionPoly_eq_zero_of_pow_eq
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi
import Theorems.hex_49.hex_07.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_pAct
import Theorems.hex_90.hex_26.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_Ti_mem
import Theorems.hex_3f.hex_4d.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_iter_of_le
import Theorems.hex_f0.hex_24.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_pow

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
theorem _root_.solution (Lev : Level LL Ks Δ) (ℓ s E : ℕ) (h1 : Lev.FiniteOrderFixed ℓ s) (hE : s ≤ E) (JS : Finset ℤ)
    (X X' : ℤ → Submodule LL D) (hI : ∀ i, X i ≠ X' i → i ∈ JS) (f : Amb LL Ks D)
    (hf : f ∈ Xi Ks X) (i : ℤ) (hi : i ≠ 0 ∨ X 0 = X' 0) :
    cf (Lev.pAct (PPoly Lev.u ℓ E JS) f) i ∈ (X' i).baseChange Ks := by
  rw [cf_pAct]
  by_cases hX : X i = X' i
  · rw [← hX]
    exact aeval_Ti_mem Lev i (X i) _ ((mem_Xi.mp hf) i)
  · have hiJ := hI i hX
    have hi0 : i ≠ 0 := by
      rintro rfl
      rcases hi with h | h
      · exact h rfl
      · exact hX h
    rw [aeval_projectionPoly_eq_zero_of_pow_eq (Ti Lev D i) Lev.u ℓ E JS i hiJ hi0
      (Ti_pow Lev (ℓ ^ E) (iter_of_le Lev.σ ℓ s E h1.1 hE) i), LinearMap.zero_apply]
    exact Submodule.zero_mem _
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
