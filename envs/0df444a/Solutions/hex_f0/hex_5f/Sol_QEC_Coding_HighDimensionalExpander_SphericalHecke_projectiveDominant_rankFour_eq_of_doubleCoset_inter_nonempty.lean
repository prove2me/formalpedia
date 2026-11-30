-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.SphericalHecke.projectiveDominant_rankFour_eq_of_doubleCoset_inter_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:13:07.353989+00:00
-- url     : https://prove2.me/submissions/9798d89b-8ac0-408f-a586-e6268581fac7

import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Theorems.hex_45.hex_48.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_projectiveDominant_first_exponent_eq_of_doubleCoset_inter_nonempty
import Theorems.hex_7b.hex_30.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_projectiveDominant_exponent_sum_eq_of_doubleCoset_inter_nonempty
import Theorems.hex_75.hex_2d.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_rankFourSecondCompoundGeneralLinear_inv_val
import Theorems.hex_8e.hex_57.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_projectiveDominant_rankFour_firstTwoSum_eq_of_doubleCoset_inter_nonempty
import Theorems.hex_77.hex_b5.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_coe_uniformizerUnit
import Theorems.hex_fc.hex_21.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_diagonalGeneralLinear_apply
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.coe_uniformizerUnit
attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.diagonalGeneralLinear_apply


attribute [local simp] QEC.Coding.HighDimensionalExpander.SphericalHecke.rankFourSecondCompoundGeneralLinear_inv_val

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped LocalTopology MatrixGroups Pointwise Valued
open Module
universe u
namespace QEC.Coding.HighDimensionalExpander.SphericalHecke
theorem _root_.solution
    (k : Type u) [Field k]
    (a b : ProjectiveDominantCoweight 3)
    (hinter : (projectiveDominantDoubleCoset k a ∩
      projectiveDominantDoubleCoset k b).Nonempty) :
    a = b := by
  have hfirst :=
    projectiveDominant_first_exponent_eq_of_doubleCoset_inter_nonempty
      k a b hinter
  have hfirstTwo :=
    projectiveDominant_rankFour_firstTwoSum_eq_of_doubleCoset_inter_nonempty
      k a b hinter
  have hsum :=
    projectiveDominant_exponent_sum_eq_of_doubleCoset_inter_nonempty
      k a b hinter
  have halast : a.toDominant.exponent (3 : Fin 4) = 0 := by
    simpa using a.last_exponent_eq_zero
  have hblast : b.toDominant.exponent (3 : Fin 4) = 0 := by
    simpa using b.last_exponent_eq_zero
  apply ProjectiveDominantCoweight.ext
  funext i
  fin_cases i
  · exact hfirst
  · change a.toDominant.exponent (1 : Fin 4) =
      b.toDominant.exponent (1 : Fin 4)
    omega
  · simp [Fin.sum_univ_succ, halast, hblast] at hsum
    change a.toDominant.exponent (2 : Fin 4) =
      b.toDominant.exponent (2 : Fin 4)
    omega
  · exact halast.trans hblast.symm
end QEC.Coding.HighDimensionalExpander.SphericalHecke
