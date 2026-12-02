-- Prove2me | solution 1 for SquareMaximality.treeCount_pos_iff_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T08:57:59.264923+00:00
-- url     : https://prove2.me/submissions/2da91259-b93e-484b-809d-ef5b9264639c

import Definitions.hex_eb.hex_b6.Def_SquareMaximality_Geometry
import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
namespace SquareMaximality
theorem _root_.solution {V : Type*} [Finite V] (G : SimpleGraph V) :
    0 < treeCount G ↔ G.Connected := by
  rw [treeCount, Finite.card_pos_iff]
  constructor
  · rintro ⟨⟨T, hTG, hT⟩⟩
    exact hT.connected.mono hTG
  · intro hG
    obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
    exact ⟨⟨T, hTG, hT⟩⟩
end SquareMaximality
