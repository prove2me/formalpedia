-- Prove2me | solution 1 for GlobalTheory.PenChart.good_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:08:44.11694+00:00
-- url     : https://prove2.me/submissions/eecd8e0a-cff1-4f6c-8ad8-11f3a88cfa84

import Mathlib
import Definitions.hex_28.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_XiEqXiOffMul
import Definitions.hex_2c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ReferenceTupleOffPrimesEmpty
import Definitions.hex_2e.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatEqOfCarries
import Definitions.hex_fd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PsiAtTransport
import Definitions.hex_b9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrsFBaseEqSelf
import Definitions.hex_bf.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CouplingCosetInFramesPreimageUnderLift
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_58.hex_59.Def_Formalism_LocalToGlobal_Columns_FixEColLevSym
import Definitions.hex_d0.hex_de.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_KerEquivFr
import Definitions.hex_d1.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemCosetInOfRes
import Theorems.hex_e4.hex_05.Thm_GlobalTheory_PenChart_intAt_eN
import Theorems.hex_d9.hex_5f.Thm_GlobalTheory_PenChart_redV_eN
import Theorems.hex_aa.hex_f6.Thm_GlobalTheory_PenChart_inv_smul_sub_mem
import Theorems.hex_17.hex_f4.Thm_GlobalTheory_PenChart_mem_cosetIn
import Theorems.hex_1c.hex_d0.Thm_Formalism_FourierDecayAlt_P_A6x6_inv_mem
import Theorems.hex_d2.hex_bc.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_inv_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_88.hex_92.Thm_Formalism_L2_Ker_frsF_smul
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_91.hex_f9.Thm_GlobalTheory_Mem_ColAd_Sm_mulVec
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5a.hex_7a.Thm_PI_KLW_Unimod_add_mem
import Theorems.hex_19.hex_32.Thm_PI_PolynomialProperness_GN_inv_mem
import Theorems.hex_43.hex_dd.Thm_PI_TwNormLat_W_mem_stdAt
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PenChart
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem GlobalTheory.Mem.Col2
open scoped Classical
variable {X : Fields} {Pr : Primes X} {R : Ranks}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)} {u : Pr.Word} {j : ℕ}
variable (Λ : LevFam X.E X.K (R.N j) Pr.vGs) (Θ : LevQFam X.E X.K (R.N j) (QE sel (mu : Chr X.F X.E X.K)))
namespace GlobalTheory.PenChart
theorem _root_.solution (hq : ∀ P : rowSG Pr sel mu, ((qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2)
    (hΛ : ∀ h ∈ Λ.grp, ∀ w : Pr.vGs, (h w).1.mulVec (Loc.eN (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) R.k) =
      Loc.eN (𝓞 X.E ⧸ w.1.asIdeal) (R.N j) R.k) (g : FrmG Λ Θ) (p p' : PtAt R sel mu cst u j)
    (e1 : p'.1.1 = g • p.1.1) (e2 : p'.1.2 = (fun v => g.1.1 v) '' p.1.2) (hp : Good p) : Good p' := by
  intro P hP
  obtain ⟨y, hy, h1⟩ := (mem_cosetIn hP).1 (hp P hP)
  obtain ⟨κ, hκ, hr⟩ := frsF_smul sel mu p.1.1 Λ Θ g P hP
  have he : Loc.eN X.E (R.N j) R.k ∈ stdAt X.E (R.N j) P.1 := TopStep.mem_stdAt.2 (intAt_eN _)
  have h2 := inv_smul_sub_mem (x := κ.1 (Loc.eN X.E (R.N j) R.k)) (k := R.k) (hq P) (TopStep.mem_stdAt.1 ((κ.2 _).2 he)) (by
    rw [hr _ he, redV_eN]
    exact hΛ _ (inv_mem g.2.1.2) ⟨P.1, hP⟩)
  refine (mem_cosetIn hP).2 ⟨g.1.1 y, e2 ▸ ⟨y, hy, rfl⟩, (κ.2 _).1 ?_⟩
  have e : κ.1 ((frsF sel mu p'.1.1 P).symm (g.1.1 y)) = (frsF sel mu p.1.1 P).symm y := by
    rw [LinearEquiv.eq_symm_apply]
    apply g.1.1.injective
    have h3 := (frsF sel mu p'.1.1 P).apply_symm_apply (g.1.1 y)
    rw [e1] at h3 ⊢
    rw [hκ] at h3
    rw [hκ]
    exact h3
  rw [map_sub, e, map_smul]
  convert add_mem h2 h1 using 1
  rw [smul_sub]
  abel
end GlobalTheory.PenChart
