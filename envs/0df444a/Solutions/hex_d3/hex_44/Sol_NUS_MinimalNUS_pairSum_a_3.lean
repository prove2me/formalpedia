-- Prove2me | solution 3 for NUS.MinimalNUS.pairSum_a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:20.531349+00:00
-- url     : https://prove2.me/submissions/8f53d57e-4bd7-4abf-a649-b9b04cc2667c

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
theorem solution (t : Sym2 (Fin n)) : pairSum (fun i => S.a i) t = S.sumMap t := by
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
  | (try unfold pairSum; try unfold S.a; try unfold S.sumMap; first | rfl | omega | ring | norm_num | simp_all | grind)
