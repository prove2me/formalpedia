-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.sum_Ghat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:23:40.199683+00:00
-- url     : https://prove2.me/submissions/6ab259ff-d7e7-4ad3-b7f1-4b43f094cd9a

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (f : Ghat V → ℝ) :
    ∑ v, f v = f Ghat.src + f Ghat.snk + ∑ e : Sym2 V, f (Ghat.edge e) := by
  have huniv : (Finset.univ : Finset (Ghat V)) =
      insert Ghat.src (insert Ghat.snk ((Finset.univ : Finset (Sym2 V)).image Ghat.edge)) := by
    ext v
    cases v <;> simp
  rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (by intro a _ b _ h; injection h)]
  ring
end LeanPool.DrossFractionalTriangleDecomposition
