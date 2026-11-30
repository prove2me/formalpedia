-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.isCompSubalgebra_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T08:05:51.372598+00:00
-- url     : https://prove2.me/submissions/2aed01bd-1c54-47a1-8077-2096e2547eae

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_83.hex_09.Thm_CompositionAlgebra_mem_double_iff
import Theorems.hex_2a.hex_f5.Thm_CompositionAlgebra_mem_double_of_mem
import Theorems.hex_8a.hex_b9.Thm_CompositionAlgebra_IsCompSubalgebra_isPure_mul_unit
import Theorems.hex_51.hex_3a.Thm_CompositionAlgebra_IsCompSubalgebra_mul_mul_unit
import Theorems.hex_1f.hex_9d.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_mul
import Theorems.hex_f2.hex_21.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_unit
import Theorems.hex_9c.hex_14.Thm_CompositionAlgebra_cstar_add
import Theorems.hex_85.hex_83.Thm_CompositionAlgebra_cstar_of_pure


set_option autoImplicit true
set_option linter.style.longLine false
open CompositionAlgebra
universe u
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C] [Nontrivial C]
variable [FiniteDimensional ℝ C]
open CompositionAlgebra.IsCompSubalgebra
variable {A : Submodule ℝ C} (hA : IsCompSubalgebra A) {u : C}
  (hu : ∀ a ∈ A, ip u a = 0) (hnu : nf u = 1)
include hA
include hu hnu
omit [FiniteDimensional ℝ C]
namespace CompositionAlgebra.IsCompSubalgebra
theorem _root_.solution : IsCompSubalgebra (double A u) where
  one_mem := mem_double_of_mem hA.one_mem
  mul_mem := by
    rintro x hx y hy
    rw [mem_double_iff] at hx hy ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    obtain ⟨c, hc, d, hd, rfl⟩ := hy
    refine ⟨a * c - cstar d * b, A.sub_mem (hA.mul_mem ha hc) (hA.mul_mem (hA.cstar_mem hd) hb),
      d * a + b * cstar c, A.add_mem (hA.mul_mem hd ha) (hA.mul_mem hb (hA.cstar_mem hc)), ?_⟩
    rw [mul_add, add_mul, add_mul, hA.mul_mul_unit hu ha hd, hA.unit_mul_mul hu b hc,
      hA.unit_mul_unit hu hnu hb hd, add_mul]
    abel
  cstar_mem := by
    rintro x hx
    rw [mem_double_iff] at hx ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    refine ⟨cstar a, hA.cstar_mem ha, -b, A.neg_mem hb, ?_⟩
    rw [cstar_add, cstar_of_pure (hA.isPure_mul_unit hu hb), neg_mul]
end CompositionAlgebra.IsCompSubalgebra
