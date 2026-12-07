-- Prove2me | solution 2 for NUS.MinimalNUS.pairSum_a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:24:47.488281+00:00
-- url     : https://prove2.me/submissions/8c6b9259-96b0-43f5-b9be-93eb34ac4374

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
