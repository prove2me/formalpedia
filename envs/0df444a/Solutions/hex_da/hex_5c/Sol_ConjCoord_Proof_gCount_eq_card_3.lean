-- Prove2me | solution 3 for ConjCoord.Proof.gCount_eq_card
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:14:38.200122+00:00
-- url     : https://prove2.me/submissions/9c99033d-b55a-411e-8ef5-48ba0ef21da5

module
public import Definitions.hex_c7.hex_42.Def_ConjCoord_Reps
public import Definitions.hex_fa.hex_1c.Def_ConjCoord_TwoSquares
set_option autoImplicit true
@[expose] public section
public section
open Finset
open ConjCoord ConjCoord.Proof
theorem solution (m : ℕ) : gCount m = (gset m).card := by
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
  | (try unfold gCount; try unfold gset; try unfold card; first | rfl | omega | ring | norm_num | simp_all | grind)
