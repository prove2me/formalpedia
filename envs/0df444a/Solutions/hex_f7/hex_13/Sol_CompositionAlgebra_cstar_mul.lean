-- Prove2me | solution 1 for CompositionAlgebra.cstar_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:02:07.208736+00:00
-- url     : https://prove2.me/submissions/1a23ee4e-6433-4e14-bbc8-4ca2e4bf05c0

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Theorems.hex_1b.hex_9b.Thm_CompositionAlgebra_ip_add_left
import Theorems.hex_1b.hex_c2.Thm_CompositionAlgebra_ip_add_right
import Theorems.hex_0d.hex_14.Thm_CompositionAlgebra_ip_sub_left
import Theorems.hex_9a.hex_c5.Thm_CompositionAlgebra_ip_sub_right
import Theorems.hex_48.hex_54.Thm_CompositionAlgebra_ip_smul_left
import Theorems.hex_54.hex_8b.Thm_CompositionAlgebra_ip_smul_right
import Theorems.hex_d5.hex_5e.Thm_CompositionAlgebra_ip_zero_left
import Theorems.hex_9a.hex_29.Thm_CompositionAlgebra_ip_zero_right
import Theorems.hex_40.hex_f6.Thm_CompositionAlgebra_ip_neg_left
import Theorems.hex_3a.hex_bd.Thm_CompositionAlgebra_ip_neg_right
import Theorems.hex_14.hex_b7.Thm_CompositionAlgebra_nf_neg
import Theorems.hex_ad.hex_09.Thm_CompositionAlgebra_cstar_apply
import Theorems.hex_c1.hex_84.Thm_CompositionAlgebra_cstar_zero
import Theorems.hex_6b.hex_9e.Thm_CompositionAlgebra_ip_one_one
import Theorems.hex_3b.hex_de.Thm_CompositionAlgebra_cstar_one
import Theorems.hex_22.hex_54.Thm_CompositionAlgebra_cstar_cstar
import Theorems.hex_74.hex_9c.Thm_CompositionAlgebra_ip_mul_one
import Theorems.hex_d2.hex_89.Thm_CompositionAlgebra_mul_add_mul
attribute [local simp] CompositionAlgebra.ip_add_left
attribute [local simp] CompositionAlgebra.ip_add_right
attribute [local simp] CompositionAlgebra.ip_sub_left
attribute [local simp] CompositionAlgebra.ip_sub_right
attribute [local simp] CompositionAlgebra.ip_smul_left
attribute [local simp] CompositionAlgebra.ip_smul_right
attribute [local simp] CompositionAlgebra.ip_zero_left
attribute [local simp] CompositionAlgebra.ip_zero_right
attribute [local simp] CompositionAlgebra.ip_neg_left
attribute [local simp] CompositionAlgebra.ip_neg_right
attribute [local simp] CompositionAlgebra.nf_neg
attribute [local simp] CompositionAlgebra.cstar_zero
attribute [local simp] CompositionAlgebra.ip_one_one
attribute [local simp] CompositionAlgebra.cstar_one
attribute [local simp] CompositionAlgebra.cstar_cstar

set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution (x y : C) : cstar (x * y) = cstar y * cstar x := by
  have hm := mul_add_mul x y
  have h1 := ip_mul_one x y
  have hxy : cstar y * cstar x
      = (2 * ip y 1 * (2 * ip x 1)) • (1 : C) - (2 * ip y 1) • x - (2 * ip x 1) • y + y * x := by
    simp only [cstar_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      ]
    module
  rw [hxy, cstar_apply, h1]
  linear_combination (norm := module) -hm
end CompositionAlgebra
