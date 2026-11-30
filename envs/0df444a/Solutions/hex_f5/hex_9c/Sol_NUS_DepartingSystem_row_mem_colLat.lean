-- Prove2me | solution 1 for NUS.DepartingSystem.row_mem_colLat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:19:06.376267+00:00
-- url     : https://prove2.me/submissions/7b696aa1-1d01-4f95-ba43-bd17b7c05d3a

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression

set_option autoImplicit false
open NUS
open MinimalNUS
open NUS.DepartingSystem
variable {p n : ℕ} {S : MinimalNUS p n} {P : S.Pairing}
variable {C V : Type*} [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
variable {B : LiveBlocks n V}
namespace NUS.DepartingSystem
theorem _root_.solution (D : DepartingSystem P B) (e : OrderedDistinct V) :
    D.row e ∈ S.colLat P :=
  Submodule.subset_span ⟨D.t e, rfl⟩
end NUS.DepartingSystem
