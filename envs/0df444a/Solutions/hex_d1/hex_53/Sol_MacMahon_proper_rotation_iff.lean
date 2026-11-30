-- Prove2me | solution 1 for MacMahon.proper_rotation_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:33:36.649147+00:00
-- url     : https://prove2.me/submissions/765c9278-37c2-4b5b-af0b-3c0e17875c29

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Theorems.hex_93.hex_2a.Thm_MacMahon_rotation_table_valid
public import Theorems.hex_39.hex_2b.Thm_MacMahon_rotation_table_complete

set_option autoImplicit true
@[expose] public section
public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open MacMahon
namespace MacMahon
theorem _root_.solution (r : Fin 6 → Fin 6) :
    ProperRotation r ↔ ∃ n : Fin 24, r = rotations n := by
  constructor
  · rintro ⟨a,b,c,h,rfl⟩
    exact rotation_table_complete a b c h
  · rintro ⟨n,rfl⟩
    exact ⟨_,_,_,rotation_table_valid n⟩
end MacMahon
