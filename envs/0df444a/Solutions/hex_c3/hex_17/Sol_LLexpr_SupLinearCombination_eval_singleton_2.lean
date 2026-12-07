-- Prove2me | solution 2 for LLexpr.SupLinearCombination.eval_singleton
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:45:38.777627+00:00
-- url     : https://prove2.me/submissions/74a797f0-1575-4441-876a-647906b3477d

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
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
