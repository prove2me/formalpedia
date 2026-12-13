-- Prove2me | solution 2 for LeanPool.K5MinorFreeChoosability.dartSymm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.416801+00:00
-- url     : https://prove2.me/submissions/992f12d2-387c-4df6-856c-bfd635d9f75f

module
public import Definitions.hex_d5.hex_17.Def_LeanPool_K5MinorFreeChoosability_Planar_Hypermap
public import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding
set_option autoImplicit true
@[expose] public section
public section
open LeanPool LeanPool.K5MinorFreeChoosability
open Equiv Equiv.Perm
variable {V : Type*} (G : SimpleGraph V)
theorem solution (d : G.Dart) : dartSymm G d = d.symm := by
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
  | (try unfold dartSymm; try unfold d.symm; first | rfl | simp_all | ring | omega | grind | aesop)
