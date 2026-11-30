-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_projectionPoly_eq_zero_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:57:51.796129+00:00
-- url     : https://prove2.me/submissions/31e4f7f8-89c7-4b74-8965-b9dcc42764cf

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
theorem _root_.solution (T : Module.End LL W) (u : LLˣ) (ℓ E : ℕ) (JS : Finset ℤ) (i : ℤ)
    (hi : i ∈ JS) (h0 : i ≠ 0)
    (hT : T ^ (ℓ ^ E) = algebraMap LL (Module.End LL W) ((u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL)) :
    Polynomial.aeval T (PPoly u ℓ E JS) = 0 := by
  unfold PPoly
  rw [← Finset.mul_prod_erase (JS.erase 0)
    (fun j => (Polynomial.X : Polynomial LL) ^ (ℓ ^ E) -
      Polynomial.C ((u ^ (j * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))
    (Finset.mem_erase.mpr ⟨h0, hi⟩)]
  simp only [map_mul]
  rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hT, sub_self, zero_mul, zero_mul]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
