-- Prove2me | solution 1 for PeterfalviProblem.Paley.powDiffConj_mem_paleySet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:45:00.059216+00:00
-- url     : https://prove2.me/submissions/60a0f698-38ac-4920-b95b-64fe95cfd762

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_60.hex_b9.Thm_PeterfalviProblem_Paley_powDiff_ne_zero
import Theorems.hex_b6.hex_fb.Thm_PeterfalviProblem_Paley_powDiffConj_add_one
section
namespace PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
section PowDiff
variable {E : ℕ}
section Conjugation
private theorem isSquare_pow_mul_inv {x y : F} (hx : IsSquare x) (hy : IsSquare y) (n : ℕ) :
    IsSquare (x ^ n * y⁻¹) := by
  obtain ⟨s, hs⟩ := hx
  obtain ⟨t, ht⟩ := hy
  refine ⟨s ^ n * t⁻¹, ?_⟩
  rw [hs, ht, mul_pow, mul_inv]
  ring
end Conjugation
end PowDiff
end PeterfalviProblem.Paley
end

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
variable {E : ℕ}
namespace PeterfalviProblem.Paley
theorem _root_.solution (hcube : ∀ z : F, z ^ (E * E * E) = z) {a : F}
    (ha : a ∈ paleySet F) (hsq : IsSquare (powDiff E a)) : powDiffConj E a ∈ paleySet F := by
  obtain ⟨ha0, hasq, ha1, ha1sq⟩ := ha
  have hw : powDiff E a ≠ 0 := powDiff_ne_zero hcube a
  refine ⟨?_, isSquare_pow_mul_inv hasq hsq E, ?_, ?_⟩
  · exact mul_ne_zero (pow_ne_zero _ ha0) (inv_ne_zero hw)
  · rw [powDiffConj_add_one hcube]
    exact mul_ne_zero (pow_ne_zero _ ha1) (inv_ne_zero hw)
  · rw [powDiffConj_add_one hcube]
    exact isSquare_pow_mul_inv ha1sq hsq E
end PeterfalviProblem.Paley
