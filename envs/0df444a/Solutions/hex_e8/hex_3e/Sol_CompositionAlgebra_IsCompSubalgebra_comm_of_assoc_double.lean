-- Prove2me | solution 1 for CompositionAlgebra.IsCompSubalgebra.comm_of_assoc_double
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T07:43:40.255118+00:00
-- url     : https://prove2.me/submissions/aa4ec197-0284-4ce6-a075-8a7dfecf910f

import Definitions.hex_b5.hex_c6.Def_CompositionAlgebras_Composition_Doubling
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Definitions.hex_db.hex_74.Def_CompositionAlgebras_Composition_Hurwitz
import Theorems.hex_b4.hex_2e.Thm_CompositionAlgebra_mulRight_injective
import Theorems.hex_2a.hex_f5.Thm_CompositionAlgebra_mem_double_of_mem
import Theorems.hex_28.hex_d0.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mem_double
import Theorems.hex_51.hex_3a.Thm_CompositionAlgebra_IsCompSubalgebra_mul_mul_unit
import Theorems.hex_62.hex_18.Thm_CompositionAlgebra_IsCompSubalgebra_unit_comm
import Theorems.hex_1f.hex_9d.Thm_CompositionAlgebra_IsCompSubalgebra_unit_mul_mul
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
attribute [local simp] CompositionAlgebra.cstar_cstar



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
theorem _root_.solution
    (h : ∀ x ∈ double A u, ∀ y ∈ double A u, ∀ z ∈ double A u, (x * y) * z = x * (y * z)) :
    ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
  have step : ∀ a ∈ A, ∀ b ∈ A, a * cstar b = cstar b * a := by
    intro a hb' b hb
    have hass := h a (mem_double_of_mem hb') u (hA.unit_mem_double) b (mem_double_of_mem hb)
    have hub : u * b = cstar b * u := by
      have hc := hA.unit_comm hu (hA.cstar_mem hb)
      rw [cstar_cstar] at hc
      exact hc.symm
    rw [hA.unit_mul_mul hu a hb, hub, hA.mul_mul_unit hu hb' (hA.cstar_mem hb)] at hass
    exact mulRight_injective hnu hass
  intro x hx y hy
  have hs := step x hx (cstar y) (hA.cstar_mem hy)
  rwa [cstar_cstar] at hs
end CompositionAlgebra.IsCompSubalgebra
