-- Prove2me | solution 1 for QEC.Coding.HighDimensionalExpander.SphericalHecke.projectiveContragredient_preimage_maximalCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T12:06:10.150688+00:00
-- url     : https://prove2.me/submissions/0cd123ef-985e-404b-833c-6dfb11af007c

import Definitions.hex_5e.hex_5f.Def_QEC_Coding_HighDimensionalExpander_Hecke_SphericalHecke
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Group.ModularCharacter
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Definitions.hex_c4.hex_2f.Def_QEC_Coding_HighDimensionalExpander_Hecke_CartanDecomposition
import Theorems.hex_67.hex_ba.Thm_QEC_Coding_HighDimensionalExpander_SphericalHecke_projectiveContragredient_mem_maximalCompact

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.HighDimensionalExpander QEC.Coding.HighDimensionalExpander.SphericalHecke
open scoped LocalTopology MatrixGroups Pointwise Valued
open Module
universe u
namespace QEC.Coding.HighDimensionalExpander.SphericalHecke
theorem _root_.solution
    {k : Type u} [Field k] {d : ℕ} :
    projectiveContragredientHom ⁻¹' (maximalCompact k d :
      Set PGL(Fin d, LocalFunctionField k)) = maximalCompact k d := by
  ext g
  constructor
  · intro hg
    have h := projectiveContragredient_mem_maximalCompact hg
    rw [projectiveContragredient_involutive] at h
    exact h
  · exact projectiveContragredient_mem_maximalCompact
end QEC.Coding.HighDimensionalExpander.SphericalHecke
