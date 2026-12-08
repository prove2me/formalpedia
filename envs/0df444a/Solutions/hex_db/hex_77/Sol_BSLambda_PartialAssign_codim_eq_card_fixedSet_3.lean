-- Prove2me | solution 3 for BSLambda.PartialAssign.codim_eq_card_fixedSet
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:16.5823+00:00
-- url     : https://prove2.me/submissions/3b8b5829-e4fa-4ca9-9789-210a85a79d7a

module
public import Definitions.hex_82.hex_8b.Def_LeanPool_BlockSpectralSensitivity_Defs_Cube
public import Definitions.hex_fc.hex_b9.Def_LeanPool_BlockSpectralSensitivity_Defs_Subcube
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.PartialAssign
variable {V : Type*}
variable [Fintype V]
theorem solution (P : PartialAssign V) : P.codim = P.fixedSet.card := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold P.codim; try unfold P.fixedSet.card; first | rfl | omega | ring | norm_num | simp_all | grind)
