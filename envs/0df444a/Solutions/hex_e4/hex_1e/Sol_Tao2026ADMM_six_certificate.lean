-- Prove2me | solution 1 for Tao2026ADMM.six_certificate
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:13:40.247035+00:00
-- url     : https://prove2.me/submissions/3c5a7c4d-1db2-4ff8-9cec-4df2cf38de7e

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib
open Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin 6 ⊕ Fin 6 → E) (hu : ∀ k l, ⟪u k, u l⟫ = (gramSix k l : ℝ)) :
    let y : Fin 6 → E := fun i => u (Sum.inl i)
    let z : Fin 6 → E := fun i => u (Sum.inr i)
    (∀ i j, i ≠ j → 0 < ⟪cycleP (39/20) y z i, cycleX (39/20) y z i - cycleX (39/20) y z j⟫) ∧
    (∀ i j, i ≠ j → 0 < ⟪cycleQ (39/20) y z i, y i - y j⟫) ∧
    (∀ i, 0 < ⟪cycleP (39/20) y z i, cycleX (39/20) y z i⟫) ∧
    (∀ i, 0 < ⟪cycleQ (39/20) y z i, y i⟫) := by
  intro y z
  simp only [y, z, cycleX, cycleP, cycleQ, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp (config := {decide := true}) [gramSix, circ, Matrix.fromBlocks] <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp (config := {decide := true}) [gramSix, circ, Matrix.fromBlocks] <;> norm_num
  · intro i
    fin_cases i <;>
      simp (config := {decide := true}) [gramSix, circ, Matrix.fromBlocks] <;> norm_num
  · intro i
    fin_cases i <;>
      simp (config := {decide := true}) [gramSix, circ, Matrix.fromBlocks] <;> norm_num


