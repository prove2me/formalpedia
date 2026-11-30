-- Prove2me | solution 1 for OpenQuantumProblem35.constantCompletion_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:06:40.952248+00:00
-- url     : https://prove2.me/submissions/ad8ad095-ce72-4a56-9f74-ee09a68cb63a

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
public import Theorems.hex_85.hex_49.Thm_OpenQuantumProblem35_mkStateVector_apply
public import Theorems.hex_f9.hex_12.Thm_OpenQuantumProblem35_permuteState_apply
public import Theorems.hex_c7.hex_59.Thm_OpenQuantumProblem35_combineFirst_leftIndex
public import Theorems.hex_0f.hex_01.Thm_OpenQuantumProblem35_combineFirst_rightIndex
public import Theorems.hex_c1.hex_b1.Thm_OpenQuantumProblem35_card_config
public import Theorems.hex_65.hex_8d.Thm_OpenQuantumProblem35_diagonalState_apply
attribute [local simp] OpenQuantumProblem35.mkStateVector_apply
attribute [local simp] OpenQuantumProblem35.permuteState_apply
attribute [local simp] OpenQuantumProblem35.combineFirst_leftIndex
attribute [local simp] OpenQuantumProblem35.combineFirst_rightIndex
attribute [local simp] OpenQuantumProblem35.card_config
attribute [local simp] OpenQuantumProblem35.diagonalState_apply

set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
namespace OpenQuantumProblem35
theorem _root_.solution {n d : ℕ} (hn : 2 ≤ n) :
    Function.Injective (@constantCompletion n d) := by
  intro x y h
  funext i
  fin_cases i
  have hpos : 0 < n - 1 := by omega
  let i0 : Fin (n - 1) := ⟨0, hpos⟩
  have h0 :
      constantCompletion (n := n) (d := d) x i0 =
        constantCompletion (n := n) (d := d) y i0 := by
    exact congrArg (fun f => f i0) h
  simpa [constantCompletion, constantConfig, i0] using h0
end OpenQuantumProblem35
