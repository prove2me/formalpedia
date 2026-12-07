-- Prove2me | solution 2 for LeanPool.CencovPetz.tangentSpace.mem_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:30.718772+00:00
-- url     : https://prove2.me/submissions/88229571-a230-4130-ac67-4c5f11402da9

module
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Order
public import Definitions.hex_fe.hex_bb.Def_LeanPool_CencovPetz_Simplex
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.CencovPetz
open scoped BigOperators
variable {α : Type*} [Fintype α]
open LeanPool.CencovPetz.tangentSpace
variable (α)
theorem solution {u : α → ℝ} :
    u ∈ tangentSpace (α := α) ↔ (∑ a, u a) = 0 := by 
  exact Iff.rfl
