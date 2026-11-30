-- Prove2me | solution 1 for NUS.MinimalNUS.mem_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:00:27.15879+00:00
-- url     : https://prove2.me/submissions/c5687c7a-fa77-439a-abcb-ce1ad5edb005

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
theorem _root_.solution (i : Fin n) : S.a i ∈ S.carrier :=
  mem_map_of_mem _ (mem_univ i)
end NUS.MinimalNUS
