-- Prove2me | solution 1 for NUS.MinimalNUS.sum_pairMul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:01:01.632928+00:00
-- url     : https://prove2.me/submissions/353440ab-8dca-4fe5-888f-b0442bca3f62

import Definitions.hex_f7.hex_92.Def_NUSLean_Defs
import Definitions.hex_87.hex_7e.Def_NUSLean_Derangement
import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice

set_option autoImplicit false
open NUS
open Finset Matrix
variable {n : ℕ}
open NUS.MinimalNUS
variable {p : ℕ} (S : MinimalNUS p n)
namespace NUS.MinimalNUS
theorem _root_.solution (t : Sym2 (Fin n)) : (S.pairMul t).sum = S.sumMap t := by
  induction t using Sym2.ind with
  | _ i j => simp
end NUS.MinimalNUS
