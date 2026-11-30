-- Prove2me | solution 1 for AlonTarsi.isPlanar_of_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:34:49.599648+00:00
-- url     : https://prove2.me/submissions/87aa7a1a-9cd0-4c8b-b45f-49df29b782a2

module
public import Definitions.hex_6b.hex_a7.Def_LeanPool_K5MinorFreeChoosability_Planar_Nonplanar
public import Definitions.hex_b9.hex_22.Def_AlonTarsiLib_PlanarSparse
public import Theorems.hex_89.hex_d9.Thm_LeanPool_K5MinorFreeChoosability_connSet_iff_induce_connected
public import Theorems.hex_54.hex_8d.Thm_LeanPool_K5MinorFreeChoosability_connSet_singleton
public import Theorems.hex_fd.hex_fc.Thm_LeanPool_K5MinorFreeChoosability_dartSymm_apply
public import Theorems.hex_51.hex_72.Thm_LeanPool_K5MinorFreeChoosability_isPlanar_of_minorModel
public import Theorems.hex_7b.hex_f8.Thm_LeanPool_K5MinorFreeChoosability_restrict_adj
attribute [local simp] LeanPool.K5MinorFreeChoosability.dartSymm_apply
attribute [local simp] LeanPool.K5MinorFreeChoosability.restrict_adj



set_option autoImplicit true
@[expose] public section
public section
open Finset Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
open AlonTarsi
variable {V : Type*}
namespace AlonTarsi
theorem _root_.solution [Finite V] {G H : SimpleGraph V} (hG : IsPlanar G) (h : H ≤ G) :
    IsPlanar H :=
  isPlanar_of_minorModel hG
    { branch := fun w => {w}
      branch_nonempty := fun w => Finset.singleton_nonempty _
      branch_connected := fun w => by
        rw [← connSet_iff_induce_connected]
        simpa using connSet_singleton G w
      branch_disjoint := fun w w' hw => by simpa using hw
      branch_adjacent := fun w w' hw => ⟨w, by simp, w', by simp, h hw⟩ }
end AlonTarsi
