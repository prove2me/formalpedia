-- Prove2me | solution 1 for MacMahon.physical_minimum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:50:46.292272+00:00
-- url     : https://prove2.me/submissions/6251d514-76b3-4be4-a013-580defc01b22

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
public import Theorems.hex_14.hex_9b.Thm_MacMahon_universal_iff_physical
public import Theorems.hex_b9.hex_1a.Thm_MacMahon_universal_minimum


set_option autoImplicit true
@[expose] public section
public section
open MacMahon
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a)
    (h : PhysicalUniversal a) : 12 ≤ total a :=
  universal_minimum a hz ((universal_iff_physical a).mpr h)
end MacMahon
