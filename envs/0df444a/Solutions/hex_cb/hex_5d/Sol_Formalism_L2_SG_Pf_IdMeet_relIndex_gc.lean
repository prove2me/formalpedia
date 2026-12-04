-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.relIndex_gc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:58:12.805164+00:00
-- url     : https://prove2.me/submissions/39d3e00d-6232-43f0-8b9d-d2ea4b97c6d6

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_f3.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCoverPf
import Definitions.hex_9e.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDensePf
import Definitions.hex_95.hex_65.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnimodularity_NatSmulMulEq
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_79.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolIndexPf
import Theorems.hex_a8.hex_9c.Thm_Formalism_L2_SG_Pf_IdMeet_rat_fst_inj
import Theorems.hex_c9.hex_25.Thm_Formalism_L2_SG_Pf_IdMeet_mem_RcS
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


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
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (c c' : X.B.I.Gf) :
    (GcS X u hK c').relIndex (GcS X u hK c) =
      (UcS X u hK c').relIndex ((RcS X u hK c).map (MonoidHom.snd _ _)) := by
  let φ : RcS X u hK c →* X.B.I.Ginf := (MonoidHom.fst _ _).comp (RcS X u hK c).subtype
  let ψ : RcS X u hK c →* X.B.I.Gf := (MonoidHom.snd _ _).comp (RcS X u hK c).subtype
  have hφ : GcS X u hK c = φ.range := by
    unfold GcS
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hψ : (RcS X u hK c).map (MonoidHom.snd _ _) = ψ.range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hcomap : (GcS X u hK c').comap φ = (UcS X u hK c').comap ψ := by
    ext r
    obtain ⟨r, hr⟩ := r
    rw [Subgroup.mem_comap, Subgroup.mem_comap]
    show r.1 ∈ GcS X u hK c' ↔ r.2 ∈ UcS X u hK c'
    obtain ⟨hrQ, hr1, -⟩ := (mem_RcS X u hK c r).1 hr
    constructor
    · rintro ⟨s, hs, hs1⟩
      obtain ⟨hsQ, -, hs2⟩ := (mem_RcS X u hK c' s).1 hs
      have e : s = r := rat_fst_inj X hsQ hrQ hs1
      rw [← e]; exact hs2
    · intro h2
      exact ⟨r, (mem_RcS X u hK c' r).2 ⟨hrQ, hr1, h2⟩, rfl⟩
  rw [hφ, hψ, ← Subgroup.index_comap, ← Subgroup.index_comap, hcomap]
end Formalism.L2.SG.Pf.IdMeet
