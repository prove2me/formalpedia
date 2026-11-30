-- Prove2me | solution 1 for NUS.DepartingSystem.promoted_neighbor_of_direct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:38:53.061048+00:00
-- url     : https://prove2.me/submissions/bf325a0a-7d44-4b44-ab8c-2b18f0ed0a8c

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_bc.hex_e0.Thm_NUS_departingLive_anchor_of_mem_right
import Theorems.hex_08.hex_48.Thm_NUS_liveLabels_card_le_two
import Theorems.hex_91.hex_11.Thm_NUS_liveLabels_departing_ne
import Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live
import Theorems.hex_11.hex_92.Thm_NUS_DepartingSystem_promoted_row_unit_of_mem_right
import Theorems.hex_84.hex_8e.Thm_NUS_DepartingSystem_promoted_unitGraph_neighbor_at

set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M) (hM1 : 1 ≤ M)
    (D : DepartingSystem P st.blocks) (e : OrderedDistinct V)
    (hmem : e.1.2 ∈ D.liveType e) (T : Finset V) (hiT : e.1.1 ∉ T) :
    ∃ y, ((st.promote T).unitGraph (8 * M)).Adj (some ⟨e.1.1, hiT⟩) y := by
  apply D.promoted_unitGraph_neighbor_at st hM hM1 e T ⟨e.1.1, hiT⟩
    (D.promoted_row_unit_of_mem_right st e hmem T hiT)
  rw [st.promote_live_coord_row]
  change st.projectedRow (D.t e) (Sum.inr e.1.1) = 1
  rw [congrFun (st.projectedRow_live e.2 (D.mem_rectangle e)) e.1.1]
  exact departingLive_anchor_of_mem_right e.1.1 e.1.2 (D.liveType e) e.2
    (liveLabels_card_le_two st.blocks _) hmem
    (liveLabels_departing_ne st.blocks e.2 (D.leaves_rectangle e))
end DepartingSystem
end NUS
