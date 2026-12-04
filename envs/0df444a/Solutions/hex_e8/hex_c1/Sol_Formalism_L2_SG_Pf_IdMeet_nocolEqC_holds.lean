-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.nocolEqC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:46:07.447224+00:00
-- url     : https://prove2.me/submissions/1fb2c503-8a15-4986-8548-ebe08e83cef2

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_3e.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiTrivOut
import Definitions.hex_1a.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPfLam
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_99.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolEqPf
import Theorems.hex_dd.hex_4f.Thm_Formalism_L2_SG_Pf_IdMeet_mem_gcS
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_61.hex_8c.Thm_Formalism_L2_SG_Pf_SlabCoverPf_nilradical_rational_lattice
import Theorems.hex_7f.hex_55.Thm_Formalism_L2_SG_Pf_nLamNfin_holds
import Theorems.hex_eb.hex_b4.Thm_Formalism_L2_SG_Pf_nLamNinf_holds
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
import Theorems.hex_88.hex_99.Thm_P2M_Formalism_L2_SG_Pf_nilradical_conj_level__bd15f1846c29


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.TermOp.IdBlocks Formalism.L2.SG.Full
  Formalism.L2.SG.PoincareInHH.Cut
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution : NOcolEqC := by
  intro D X Y u ρ
  ext s
  rw [SetLike.mem_coe, mem_gcS]
  constructor
  · rintro ⟨x, n, hx, rfl, hn⟩
    exact ⟨x, ratLink_mem X hx, rfl, nLamNinf_holds D X u _ x n hx hn, nLamNfin_holds D X u _ x n hx hn,
      (nilradical_conj_level' D X Y u ρ x n hn hx).1⟩
  · rintro ⟨γ, hG, rfl, hN, hF, hk⟩
    exact Formalism.L2.SG.Pf.SlabCoverPf.nilradical_rational_lattice D X Y u ρ γ (Formalism.L2.SG.Closed.level_subgroup_properties X) hG hN hF hk
end Formalism.L2.SG.Pf.IdMeet
