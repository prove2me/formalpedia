-- Prove2me | solution 1 for AME125.lift_leftIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:08:51.078743+00:00
-- url     : https://prove2.me/submissions/279fe16c-4ddc-4205-b0ee-263135d68b53

module
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
public import Definitions.hex_e6.hex_88.Def_AME125_GraphState
public import Theorems.hex_c1.hex_b1.Thm_OpenQuantumProblem35_card_config
public import Theorems.hex_c7.hex_59.Thm_OpenQuantumProblem35_combineFirst_leftIndex
public import Theorems.hex_0f.hex_01.Thm_OpenQuantumProblem35_combineFirst_rightIndex
public import Theorems.hex_65.hex_8d.Thm_OpenQuantumProblem35_diagonalState_apply
public import Theorems.hex_85.hex_49.Thm_OpenQuantumProblem35_mkStateVector_apply
public import Theorems.hex_f9.hex_12.Thm_OpenQuantumProblem35_permuteState_apply
attribute [local simp] OpenQuantumProblem35.card_config
attribute [local simp] OpenQuantumProblem35.combineFirst_leftIndex
attribute [local simp] OpenQuantumProblem35.combineFirst_rightIndex
attribute [local simp] OpenQuantumProblem35.diagonalState_apply
attribute [local simp] OpenQuantumProblem35.mkStateVector_apply
attribute [local simp] OpenQuantumProblem35.permuteState_apply



set_option autoImplicit false
@[expose] public section
public section
open AME125
open OpenQuantumProblem35
open scoped Matrix
namespace AME125
theorem _root_.solution {n m : ℕ} (hm : m ≤ n) (v : Fin m → ZMod 5) (i : Fin m) :
    lift (n := n) v (leftIndex hm i) = v i := by
  simp [lift, leftIndex, i.2]
end AME125
