-- Prove2me | solution 1 for PeterfalviProblem.SL2.upper_one_mem_normalizer_zpowers_elemY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:53:40.421008+00:00
-- url     : https://prove2.me/submissions/3035207f-5f28-465f-9798-8486794f6d11

import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Definitions.hex_e4.hex_b5.Def_PeterfalviProblem_SL2Example
import Theorems.hex_2f.hex_49.Thm_PeterfalviProblem_mem_normalizer_zpowers_of_inv_self
import Theorems.hex_96.hex_31.Thm_PeterfalviProblem_SL2_upper_one_inv
import Theorems.hex_fc.hex_d1.Thm_PeterfalviProblem_SL2_upper_one_conj_elemY

set_option autoImplicit false
open PeterfalviProblem
open Matrix
open scoped Pointwise
open PeterfalviProblem.SL2
variable {F : Type*} [Field F]
variable [CharP F 2]
namespace PeterfalviProblem.SL2
theorem _root_.solution :
    upper (1 : F) ∈ Subgroup.normalizer
      ((Subgroup.zpowers (elemY (F := F))) : Set (SpecialLinearGroup (Fin 2) F)) := by
  refine mem_normalizer_zpowers_of_inv_self upper_one_inv ?_
  rw [upper_one_conj_elemY]
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 2
end PeterfalviProblem.SL2
