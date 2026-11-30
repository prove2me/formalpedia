-- Prove2me | solution 1 for NUS.departingLive_label_of_mem_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:30:03.791527+00:00
-- url     : https://prove2.me/submissions/a30d2a98-c33b-487f-b553-f47a68add3aa

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_da.hex_d2.Thm_NUS_departingLive_comm
import Theorems.hex_bc.hex_e0.Thm_NUS_departingLive_anchor_of_mem_right

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution {V : Type*} [DecidableEq V]
    (i j : V) (ν : Multiset V) (hij : i ≠ j) (hcard : ν.card ≤ 2)
    (hmem : i ∈ ν) (hne : ν ≠ {i, j}) : departingLive i j ν j = 1 := by
  rw [departingLive_comm]
  apply departingLive_anchor_of_mem_right j i ν hij.symm hcard hmem
  intro h
  apply hne
  exact h.trans (Multiset.pair_comm j i)
end NUS
