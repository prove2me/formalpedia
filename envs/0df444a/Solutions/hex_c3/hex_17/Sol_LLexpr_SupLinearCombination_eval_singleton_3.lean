-- Prove2me | solution 3 for LLexpr.SupLinearCombination.eval_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:34.122481+00:00
-- url     : https://prove2.me/submissions/f9ef5f1e-0cbb-4f48-a0bc-364fd5818a9c

module
public import Definitions.hex_c3.hex_ac.Def_LeanPool_OrderClosures_BanLat_Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Definitions.hex_8e.hex_1e.Def_LeanPool_OrderClosures_BanLat_LLexpr
set_option autoImplicit true
@[expose] public section
public section
open LLexpr
open scoped BigOperators
variable {n : ℕ}
open LLexpr.SupLinearCombination
theorem solution {X : Type*} [AddCommGroup X] [Lattice X]
    [IsOrderedAddMonoid X] [VectorLattice X] (a : Fin n → ℝ) (x : Fin n → X) :
    (singleton a).eval x = Fintype.linearCombination ℝ x a := by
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
  | (try unfold singleton; try unfold eval; try unfold Fintype.linearCombination; first | rfl | simp_all | ring | omega | grind | aesop)
