-- Prove2me | solution 1 for Nikodym.MultiQuad.sgn_mul_sgn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:01:19.242309+00:00
-- url     : https://prove2.me/submissions/cae47ad6-164f-46a5-873f-320b163f633b

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (ε : Fin m → ℤˣ) (S T : Finset (Fin m)) :
    sgn ε S * sgn ε T = sgn ε (S ∆ T) := by
  simp only [sgn]
  rw [← prod_union_inter (s₁ := S) (s₂ := T)]
  have hunion : S ∪ T = S ∆ T ∪ S ∩ T := by
    ext x
    simp [mem_symmDiff]
    tauto
  have hdisj : Disjoint (S ∆ T) (S ∩ T) := by
    refine disjoint_left.2 fun x hx hxi ↦ ?_
    simp [mem_symmDiff] at hx
    simp at hxi
    tauto
  rw [hunion, prod_union hdisj, mul_assoc, ← sq, ← prod_pow]
  simp [pow_two, Int.units_coe_mul_self]
end Nikodym.MultiQuad
