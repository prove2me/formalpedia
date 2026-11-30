-- Prove2me | solution 1 for LeanPool.K5MinorFreeChoosability.facePerm_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:09:03.499492+00:00
-- url     : https://prove2.me/submissions/ae5a399a-bb15-4ee3-9cad-6398d0ac662c

module
public import Definitions.hex_f5.hex_59.Def_LeanPool_K5MinorFreeChoosability_Planar_MinorClosed
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} {G : SimpleGraph V}
variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ
namespace LeanPool.K5MinorFreeChoosability
theorem _root_.solution (d : G.Dart) : ((σ * dartSymm G) d).fst = d.snd := by
  simp [hσ.fst_apply]
end LeanPool.K5MinorFreeChoosability
