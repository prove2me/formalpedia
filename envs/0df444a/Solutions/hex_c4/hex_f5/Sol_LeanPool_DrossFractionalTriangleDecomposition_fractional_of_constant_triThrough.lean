-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.fractional_of_constant_triThrough
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:29:34.698151+00:00
-- url     : https://prove2.me/submissions/cae4ca7d-f072-483b-b0a2-506dd7f91efd

module
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Mathlib.Tactic.Positivity
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase

set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : ℕ) (hT : 0 < T) (hconst : ∀ e ∈ G.edgeFinset, triThrough G e = T) :
    FractionalTriangleDecomp G := by
  refine ⟨fun _ => 1 / (T : ℝ), fun _ => by positivity, ?_⟩
  intro e he
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (triThrough G e : ℝ) * (1 / (T : ℝ)) = 1
  rw [hconst e he]
  have : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  field_simp
end LeanPool.DrossFractionalTriangleDecomposition
