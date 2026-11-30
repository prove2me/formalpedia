-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.face_ne_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:15:51.993241+00:00
-- url     : https://prove2.me/submissions/ce708ac2-7e85-46df-8c63-74a3af66763f

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_da.hex_62.Thm_LeanPool_K5MinorFreeChoosability_facePerm_fst

set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution (d : G.Dart) : (σ * dartSymm G) d ≠ d := fun h => by
  have := facePerm_fst hσ d
  rw [h] at this
  exact d.adj.ne this
end LeanPool.K5MinorFreeChoosability
