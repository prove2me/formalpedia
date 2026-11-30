-- Prove2me | solution 1 for MacMahon.winners_iff_two_triangles
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:21:54.296131+00:00
-- url     : https://prove2.me/submissions/eae1f6b9-451d-44a9-af9f-38f5389a4e55

module
public import Definitions.hex_d7.hex_7c.Def_MacMahon_Definitions
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Theorems.hex_bd.hex_bb.Thm_MacMahon_winner_two_triangles
public import Theorems.hex_4d.hex_dc.Thm_MacMahon_partition_complete

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) :
    (∃ b : Fin 10, a = winner b) ↔
    ∃ s : Finset Label, s.card = 3 ∧ a = twoTriangles s := by
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨triple b, winner_two_triangles b⟩
  · rintro ⟨s,hs,rfl⟩
    exact partition_complete s hs
end MacMahon
