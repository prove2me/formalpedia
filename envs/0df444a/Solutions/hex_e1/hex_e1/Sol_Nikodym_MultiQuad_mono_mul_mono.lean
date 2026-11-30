-- Prove2me | solution 1 for Nikodym.MultiQuad.mono_mul_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:07:31.126455+00:00
-- url     : https://prove2.me/submissions/9fef8706-a820-45ad-a532-8a226c24b62c

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_01.hex_ec.Thm_Nikodym_MultiQuad_mono_eq_prod_gen

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (S T : Finset (Fin m)) :
    mono r S * mono r T =
      (∏ j ∈ S ∩ T, (r j : Order r)) * mono r (S ∆ T) := by
  simp only [mono_eq_prod_gen]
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
  simp_rw [gen_sq]
  rw [mul_comm]
end Nikodym.MultiQuad
