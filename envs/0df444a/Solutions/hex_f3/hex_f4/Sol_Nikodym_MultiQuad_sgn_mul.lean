-- Prove2me | solution 1 for Nikodym.MultiQuad.sgn_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:40.946746+00:00
-- url     : https://prove2.me/submissions/8f882495-be87-4b32-808b-8b1e4f656c49

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (ε δ : Fin m → ℤˣ) (S : Finset (Fin m)) :
    sgn (ε * δ) S = sgn ε S * sgn δ S := by
  simp [sgn, Pi.mul_apply, Units.val_mul, prod_mul_distrib]
end Nikodym.MultiQuad
