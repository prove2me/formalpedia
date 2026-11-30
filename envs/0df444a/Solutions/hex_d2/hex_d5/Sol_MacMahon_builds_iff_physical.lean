-- Prove2me | solution 1 for MacMahon.builds_iff_physical
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:36:57.621831+00:00
-- url     : https://prove2.me/submissions/8100f808-f150-40bb-8c30-98fd9d9912b5

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Theorems.hex_9e.hex_8a.Thm_MacMahon_face_corner_equivalence

set_option autoImplicit true
@[expose] public section
public section
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open MacMahon
namespace MacMahon
theorem _root_.solution (a : Inventory) (i j : Label) (h : i ≠ j) :
    Builds a (i,j) ↔ PhysicalBuilds a (i,j) := by
  constructor <;> rintro ⟨f,hf⟩ <;> refine ⟨f, ?_⟩ <;> intro k
  · exact (face_corner_equivalence i j h (f k).1 k).mp (hf k)
  · exact (face_corner_equivalence i j h (f k).1 k).mpr (hf k)
end MacMahon
