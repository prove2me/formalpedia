-- Prove2me | solution 1 for NUS.MinimalNUS.pairSum_a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:00:36.739618+00:00
-- url     : https://prove2.me/submissions/66c3c215-bb39-4e1d-8285-e8d131625f86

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
theorem _root_.solution (t : Sym2 (Fin n)) : pairSum (fun i => S.a i) t = S.sumMap t := by
  induction t using Sym2.ind with
  | _ i j => rfl
end NUS.MinimalNUS
