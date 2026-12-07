-- Prove2me | solution 1 for GlobalTheory.Mem.R3.DTheta.rowProj_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:45:24.100632+00:00
-- url     : https://prove2.me/submissions/7bc8690c-b5a8-475f-b43c-8f2634f822d3

import Mathlib
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Definitions.hex_ab.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLiftFlagGroupInv
import Definitions.hex_fd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsVecOfNe
import Definitions.hex_28.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowProjHolds
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_6c.hex_47.Thm_GlobalTheory_GardingVec_sm_ne_bot
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_dc.hex_50.Thm_GlobalTheory_KapRedII_ipM_smul_of_vec
import Theorems.hex_13.hex_17.Thm_GlobalTheory_KeepLevel_goodProjector_levelMultiplicitySpace_mem_goodRows
import Theorems.hex_d4.hex_7d.Thm_GlobalTheory_Mem_Th_multAt_zero
import Theorems.hex_2f.hex_24.Thm_GlobalTheory_ProjectorAdjoint_eC_inv
import Theorems.hex_36.hex_2e.Thm_GlobalTheory_ProjectorAdjoint_ipM_gaL
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_42.hex_99.Thm_GlobalTheory_SchurConst_exists_vec
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_58.hex_d2.Thm_P2M_GlobalTheory_KapRedII_nP_pos__f5cd9af56deb
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.DTheta
namespace GlobalTheory.Mem.R3.DTheta
theorem _root_.solution : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type) (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), Pins R F cG → Holds R F → GlobalTheory.Mem.R3.DTheta.RowProj R.toRealDat F.lv2 := by
  intro hP D G _ _ Pl0 I0 T A3 Ks _ _ _ R F cG hPins hHolds
  have hb := hPins.char.base
  intro b t w hw
  have h1 := GlobalTheory.KeepLevel.goodProjector_levelMultiplicitySpace_mem_goodRows hb.lev hb.models.inf hb.grp.record (R.toRealDat.levR F.lv2 b) t hw
  refine ⟨h1, fun c hc => ?_⟩
  have hcfix : postOn (R.MY 0) R.e0 c = c := sub_eq_zero.1 (LinearMap.mem_ker.1 hc.2)
  have hc0 : c ∈ Mult R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) := by
    have := GlobalTheory.Mem.Th.multAt_le R.toRealDat (R.toRealDat.levR F.lv2 b) t 0 ((GlobalTheory.Mem.Th.multAt_zero R.toRealDat _ t).symm ▸ hc.1)
    rwa [GlobalTheory.Mem.Th.multAt_zero] at this
  have hw0 : w ∈ Mult R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) := by
    have := GlobalTheory.Mem.Th.multAt_le R.toRealDat (R.toRealDat.levR F.lv2 b) t 0 hw
    rwa [GlobalTheory.Mem.Th.multAt_zero] at this
  obtain ⟨v, hv⟩ := GlobalTheory.SchurConst.exists_vec (R.MY 0) (GlobalTheory.GardingVec.sm_ne_bot D _ _ (R.MY 0))
  have ha : 0 < (RealDat.nP F.lv2 b)⁻¹ := inv_pos.2 (GlobalTheory.KapRedII.nP_pos' F.lv2 b)
  rw [GlobalTheory.KapRedII.ipM_smul_of_vec _ _ _ _ _ ha v hv, GlobalTheory.KapRedII.ipM_smul_of_vec _ _ _ _ _ ha v hv]
  congr 1
  conv_lhs => rw [← hcfix]
  exact GlobalTheory.ProjectorAdjoint.ipM_gaL (L := R.dat0 R.triv) hP hb.models.inf hb.models.ν0.1.1 hb.models.ν0.2 R.eG _
    (GlobalTheory.ProjectorAdjoint.eC_inv R.toRealDat hb.grp.record) hc0 hw0
end GlobalTheory.Mem.R3.DTheta
