-- Prove2me | solution 3 for QuadraticFloor.kap_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:10:14.982366+00:00
-- url     : https://prove2.me/submissions/89c213e9-f91e-4078-88fa-5e2dd7360f6a

module
public import Definitions.hex_11.hex_b6.Def_QuadraticFloor_RootCount
public import Definitions.hex_da.hex_52.Def_QuadraticFloor_Eta
set_option autoImplicit true
@[expose] public section
public section
open QuadraticFloor
open Finset
theorem solution (p : ℕ) : kap p 1 = 1 := by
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
  | (try unfold kap; first | rfl | simp_all | ring | omega | grind | aesop)
