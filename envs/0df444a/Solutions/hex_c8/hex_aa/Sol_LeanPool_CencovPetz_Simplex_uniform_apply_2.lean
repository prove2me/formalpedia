-- Prove2me | solution 2 for LeanPool.CencovPetz.Simplex.uniform_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:57:54.732544+00:00
-- url     : https://prove2.me/submissions/18137902-856b-4935-80d0-85a0cf2a932d

module
public import Definitions.hex_fe.hex_bb.Def_LeanPool_CencovPetz_Simplex
public import Definitions.hex_16.hex_4e.Def_LeanPool_CencovPetz_Uniform
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Definitions.hex_50.hex_b7.Def_LeanPool_CencovPetz_UniformSimplex
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
variable {α : Type*} [Fintype α] [Nonempty α]
open LeanPool.CencovPetz.Simplex
theorem solution (a : α) :
    (uniform (α := α)).p a = 1 / (Fintype.card α : ℝ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
