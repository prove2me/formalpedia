-- Prove2me | solution 1 for AHU.Matrix.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:06:18.322713+00:00
-- url     : https://prove2.me/submissions/5e83a07a-112c-462e-8340-74ebd0ba15a9

import Mathlib
import Definitions.hex_e8.hex_80.Def_AHU_Matrix_StraightLineProgram

set_option autoImplicit false

open Matrix AHU.Matrix


def strassenProg : StraightLineProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Fin 2 × Fin 2) where
  instrs := [
      { op := ArithOp.add, lhs := Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inl (⟨1, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.add, lhs := Sum.inl (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inr (⟨1, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.mul, lhs := Sum.inr 0, rhs := Sum.inr 1 },
      { op := ArithOp.add, lhs := Sum.inl (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inl (⟨1, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.mul, lhs := Sum.inr 3, rhs := Sum.inl (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)) },
      { op := ArithOp.sub, lhs := Sum.inl (Sum.inr (⟨0, by omega⟩, ⟨1, by omega⟩)), rhs := Sum.inl (Sum.inr (⟨1, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.mul, lhs := Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inr 5 },
      { op := ArithOp.sub, lhs := Sum.inl (Sum.inr (⟨1, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)) },
      { op := ArithOp.mul, lhs := Sum.inl (Sum.inl (⟨1, by omega⟩, ⟨1, by omega⟩)), rhs := Sum.inr 7 },
      { op := ArithOp.add, lhs := Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.mul, lhs := Sum.inr 9, rhs := Sum.inl (Sum.inr (⟨1, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.sub, lhs := Sum.inl (Sum.inl (⟨1, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩)) },
      { op := ArithOp.add, lhs := Sum.inl (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inr (⟨0, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.mul, lhs := Sum.inr 11, rhs := Sum.inr 12 },
      { op := ArithOp.sub, lhs := Sum.inl (Sum.inl (⟨0, by omega⟩, ⟨1, by omega⟩)), rhs := Sum.inl (Sum.inl (⟨1, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.add, lhs := Sum.inl (Sum.inr (⟨1, by omega⟩, ⟨0, by omega⟩)), rhs := Sum.inl (Sum.inr (⟨1, by omega⟩, ⟨1, by omega⟩)) },
      { op := ArithOp.mul, lhs := Sum.inr 14, rhs := Sum.inr 15 },
      { op := ArithOp.add, lhs := Sum.inr 2, rhs := Sum.inr 8 },
      { op := ArithOp.sub, lhs := Sum.inr 17, rhs := Sum.inr 10 },
      { op := ArithOp.add, lhs := Sum.inr 18, rhs := Sum.inr 16 },
      { op := ArithOp.add, lhs := Sum.inr 6, rhs := Sum.inr 10 },
      { op := ArithOp.add, lhs := Sum.inr 4, rhs := Sum.inr 8 },
      { op := ArithOp.sub, lhs := Sum.inr 2, rhs := Sum.inr 4 },
      { op := ArithOp.add, lhs := Sum.inr 22, rhs := Sum.inr 6 },
      { op := ArithOp.add, lhs := Sum.inr 23, rhs := Sum.inr 13 }
  ]
  out := fun ij =>
    if ij = (⟨0, by omega⟩, ⟨0, by omega⟩) then Sum.inr 19
    else if ij = (⟨0, by omega⟩, ⟨1, by omega⟩) then Sum.inr 20
    else if ij = (⟨1, by omega⟩, ⟨0, by omega⟩) then Sum.inr 21
    else Sum.inr 24

theorem solution :
    ∃ π : StraightLineProgram ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) (Fin 2 × Fin 2),
      ComputesProduct 2 π ∧ π.mulCount = 7 ∧ π.addSubCount = 18 := by
  refine ⟨strassenProg, ?_, ?_, ?_⟩
  · constructor
    · constructor
      · intro t
        fin_cases t <;> simp [strassenProg, StraightLineProgram.OperandOK]
      · intro o
        obtain ⟨i, j⟩ := o
        fin_cases i <;> fin_cases j <;> simp [strassenProg, StraightLineProgram.OperandOK]
    · intro R _ A B
      funext ij
      obtain ⟨i, j⟩ := ij
      fin_cases i <;> fin_cases j <;>
        simp only [strassenProg, StraightLineProgram.eval, StraightLineProgram.results,
          StraightLineProgram.operandValue, StraightLineProgram.ArithOp.eval, productInputs,
          Matrix.mul_apply, Fin.sum_univ_two, List.foldl_cons, List.foldl_nil,
          List.getD_cons_zero, List.getD_cons_succ] <;>
        simp [productInputs] <;>
        noncomm_ring
  · rfl
  · rfl
