-- Prove2me | solution 1 for GlobalTheory.Unfold.IotaGlob.smulLat_le_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:56.225157+00:00
-- url     : https://prove2.me/submissions/7e671d06-cd69-4b7c-a23a-3d7cad603494

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_98.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalGraphEqOfLocalIotaAgree
import Theorems.hex_38.hex_08.Thm_GlobalTheory_Unfold_IotaGlob_smul_mem_latP
import Theorems.hex_62.hex_ce.Thm_GlobalTheory_Unfold_IotaGlob_gsmul_mem
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.IotaGlob
variable {D : D7}
namespace GlobalTheory.Unfold.IotaGlob
theorem _root_.solution (Z : LocDat D) (p : PlF D) (c u v : (D.s.atP p).Ep) (hv : v ∈ (Z.M p).L.O)
    (hg : ((gS D : ℕ) : (D.s.atP p).Ep) = u * c) (huv : u * v = 1) (Λ : LV D) (w : Vp D p)
    (hw : w ∈ (locH Z p).smulLat c (lattice₂ D Z.M p Λ)) :
    w ∈ lattice₂ D Z.M p (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ) := by
  unfold Loc.HermSp.smulLat at hw
  refine (Submodule.span_le.2 ?_) hw
  rintro _ ⟨z, hz, rfl⟩
  have e : c • z = v • (((gS D : ℕ) : (D.s.atP p).Ep) • z) := by
    rw [hg, smul_smul, ← mul_assoc, mul_comm v u, huv, one_mul]
  show c • z ∈ _
  rw [e]
  exact smul_mem_latP Z p _ hv (gsmul_mem Z p Λ hz)
end GlobalTheory.Unfold.IotaGlob
