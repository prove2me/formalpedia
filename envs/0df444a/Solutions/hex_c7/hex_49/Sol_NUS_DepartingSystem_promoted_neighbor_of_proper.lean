-- Prove2me | solution 1 for NUS.DepartingSystem.promoted_neighbor_of_proper
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:02.36487+00:00
-- url     : https://prove2.me/submissions/eaa1fa71-df19-4b25-80fc-145fa02e005b

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_92.hex_ae.Thm_NUS_departingLive_anchor_of_not_mem
import Theorems.hex_f2.hex_60.Thm_NUS_CompressionState_projectedRow_live
import Theorems.hex_80.hex_de.Thm_NUS_DepartingSystem_promoted_row_unit_of_proper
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
    (hproper : IsProperDeparture e.1.1 e.1.2 (D.liveType e))
    (T : Finset V) (hiT : e.1.1 ∉ T) (hjT : e.1.2 ∈ T)
    (hhit : ∃ u ∈ T, u ∈ D.liveType e) :
    ∃ y, ((st.promote T).unitGraph (8 * M)).Adj (some ⟨e.1.1, hiT⟩) y := by
  apply D.promoted_unitGraph_neighbor_at st hM hM1 e T ⟨e.1.1, hiT⟩
    (D.promoted_row_unit_of_proper st e hproper T hiT hjT hhit)
  rw [st.promote_live_coord_row]
  change st.projectedRow (D.t e) (Sum.inr e.1.1) = 1
  rw [congrFun (st.projectedRow_live e.2 (D.mem_rectangle e)) e.1.1]
  exact departingLive_anchor_of_not_mem e.1.1 e.1.2 (D.liveType e) e.2 hproper.1
end DepartingSystem
end NUS
