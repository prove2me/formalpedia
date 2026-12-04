-- Prove2me | solution 1 for GlobalTheory.IotaLocA.smul_mem_localLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:17:35.851854+00:00
-- url     : https://prove2.me/submissions/15872b3d-0d17-4325-9241-d623071376d9

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_0f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerPreimageEqOfLocalInnerLatticeEq
import Definitions.hex_70.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalInnerLatticeEqOfInnerPreimageEq
import Definitions.hex_44.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ApproxGen
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_00.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IoEqOfGraph
import Theorems.hex_71.hex_40.Thm_GlobalTheory_IotaLocA_hO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
open GlobalTheory GlobalTheory.IotaLocA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) (p : PlF D)
namespace GlobalTheory.IotaLocA
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {a : (D.s.atP p).Ep} (ha : a ∈ (D.s.atP p).O)
    {v : Vp D p} (hv : v ∈ lattice₂ D Zd.M p Λ) : a • v ∈ lattice₂ D Zd.M p Λ :=
  (lattice₂ D Zd.M p Λ).smul_mem (⟨a, by rw [hO Zd p]; exact ha⟩ : (Zd.M p).L.O) hv
end GlobalTheory.IotaLocA
