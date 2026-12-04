-- Prove2me | solution 1 for PositivityTheory.Sph.M2.locComm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:19:42.342241+00:00
-- url     : https://prove2.me/submissions/225b8264-a18b-4b55-b24f-f3ec6d842a81

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_07.hex_40.Def_Development_WeilBound_ThetaLifts_SphericalLattices_MemRangeOfEntries
import Theorems.hex_82.hex_f5.Thm_PositivityTheory_Sph_M2_Comm_relIndex_conj_inf
import Theorems.hex_4d.hex_fd.Thm_PositivityTheory_Sph_M2_Comm_relIndex_conj_swap
import Theorems.hex_32.hex_6e.Thm_PositivityTheory_Sph_M2_Comm_relIndex_intGL
import Theorems.hex_46.hex_3b.Thm_PositivityTheory_Sph_M2_Comm_KPW_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
namespace PositivityTheory.Sph.M2
theorem _root_.solution : LocCommSt := by
  intro L _ _ ϖ c q h m p hp
  rw [Comm.KPW_eq]
  exact ⟨Comm.relIndex_conj_inf _ _ p hp (Comm.relIndex_intGL ϖ c q h m p),
    Comm.relIndex_conj_swap _ p
      (Comm.relIndex_conj_inf _ _ p⁻¹ (Subgroup.inv_mem _ hp) (Comm.relIndex_intGL ϖ c q h m p⁻¹))⟩
end PositivityTheory.Sph.M2
