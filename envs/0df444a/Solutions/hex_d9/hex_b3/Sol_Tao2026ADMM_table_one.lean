-- Prove2me | solution 1 for Tao2026ADMM.table_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:04:58.267377+00:00
-- url     : https://prove2.me/submissions/be1e2ff6-211e-42af-8b74-a9a40785cbf2

import Definitions.hex_07.hex_78.Def_Tao2026ADMM_Defs
import Mathlib
open Tao2026ADMM

open scoped RealInnerProductSpace
open Filter Topology

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : Fin 6 ⊕ Fin 6 → E) (hu : ∀ k l, ⟪u k, u l⟫ = (gramSix k l : ℝ)) :
    let y : Fin 6 → E := fun i => u (Sum.inl i)
    let z : Fin 6 → E := fun i => u (Sum.inr i)
    let x := cycleX (39/20) y z
    let p := cycleP (39/20) y z
    let q := cycleQ (39/20) y z
    ⟪p 0, x 0 - x 1⟫ = 667/1521 ∧ ⟪p 0, x 0 - x 2⟫ = 3953/1521 ∧
    ⟪p 0, x 0 - x 3⟫ = 84382/507 ∧ ⟪p 0, x 0 - x 4⟫ = 3290/1521 ∧
    ⟪p 0, x 0 - x 5⟫ = 1339771/1521 ∧
    ⟪q 0, y 0 - y 1⟫ = 5/3 ∧ ⟪q 0, y 0 - y 2⟫ = 5342/39 ∧ ⟪q 0, y 0 - y 3⟫ = 3553/39 ∧
    ⟪q 0, y 0 - y 4⟫ = 16/13 ∧ ⟪q 0, y 0 - y 5⟫ = 1087/39 ∧
    ⟪p 0, x 0⟫ = 267058/1521 ∧ ⟪q 0, y 0⟫ = 1676/39 := by
  intro y z x p q
  simp only [y, z, x, p, q, cycleX, cycleP, cycleQ, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hu]
  simp (config := {decide := true}) [gramSix, circ, Matrix.fromBlocks]
  norm_num


