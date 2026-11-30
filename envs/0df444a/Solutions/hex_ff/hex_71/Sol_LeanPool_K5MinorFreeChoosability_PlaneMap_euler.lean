-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.PlaneMap.euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:20:23.696248+00:00
-- url     : https://prove2.me/submissions/c3afc1f9-e710-4e86-9e94-9743e08ae122

module
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
public import Theorems.hex_61.hex_e7.Thm_LeanPool_K5MinorFreeChoosability_card_edgeSet_eq_cycleCount
public import Theorems.hex_60.hex_68.Thm_LeanPool_K5MinorFreeChoosability_card_dart_eq_two_mul

set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} (G : SimpleGraph V)
namespace LeanPool.K5MinorFreeChoosability
namespace PlaneMap
theorem _root_.solution [Finite V] {G : SimpleGraph V} (M : PlaneMap G) :
    (cycleCount M.rot : ℤ) - Nat.card G.edgeSet + M.numFaces =
      2 * numComponents M.rot (dartSymm G) := by
  have h := M.eulerDefect_eq_zero
  have h2 := card_dart_eq_two_mul G
  rw [card_edgeSet_eq_cycleCount]
  unfold eulerDefect at h
  unfold PlaneMap.numFaces PlaneMap.facePerm
  omega
end PlaneMap
end LeanPool.K5MinorFreeChoosability
