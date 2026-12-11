-- Prove2me | solution 1 for GlobalTheory.Plug.wPt_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T20:57:50.095017+00:00
-- url     : https://prove2.me/submissions/9b88767c-957b-45c6-aca4-0bd06e1395eb

import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_RunsAlong
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WPtFrame
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj Formalism.L2.Theta GlobalTheory.RunJoin GlobalTheory.FinalJoin GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Plug
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Plug
theorem _root_.solution : ∀ (𝒮 : Slots) (K : Ctx) (p : WPt 𝒮 K), p.x.what₂.r.z.R.C = Fr.at (p.w.st p.Z) p.f ∧ GlobalTheory.Mem.Col2.TC.cf p.w.I p.w.l p.Z = Fr.at (p.w.st p.Z) p.f ∧ ∃ μ0, p.x.what₂.r.z.R.toRealDat.toLevCh.Is μ0 := by
  intro 𝒮 K p
  have hC : Fr.at (p.w.st p.Z) p.w.I.C = Fr.at (p.w.st p.Z) p.f := congrArg (Fr.at (p.w.st p.Z)) p.w.C_eq
  refine ⟨?_, ?_, ⟨_, p.x.what₂.r.z.lev.is⟩⟩
  · exact p.x.what₂.r.z.lev.C.trans hC
  · exact (rfl : GlobalTheory.Mem.Col2.TC.cf p.w.I p.w.l p.Z = Fr.at (p.w.st p.Z) p.w.I.C).trans hC
end GlobalTheory.Plug
