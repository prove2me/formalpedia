-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:29:33.187788+00:00
-- url     : https://prove2.me/submissions/9c969323-f189-4693-a7b9-06577b114c19

import Definitions.hex_c8.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_GrowPHolds
import Definitions.hex_91.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PrHolds
import Definitions.hex_f5.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_CptRepMemTypePart
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_4b.hex_b0.Thm_GlobalTheory_Chain_LiftReg_Tame_comp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_9a.hex_bf.Thm_GlobalTheory_Dec_TauExt_conj_conj
import Theorems.hex_d6.hex_2d.Thm_GlobalTheory_FinWeilO_coe_smul
import Theorems.hex_0e.hex_75.Thm_GlobalTheory_FinWeil_GamAlg_conj_conj
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e6.hex_42.Thm_GlobalTheory_GaugeEx_HermMod_conj_conj
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_f6.hex_5c.Thm_GlobalTheory_GrowthComplete_complete
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_3a.hex_90.Thm_GlobalTheory_LowTypeDetermined_conj_conj
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_2c.Thm_GlobalTheory_Mem_Chr_AntiExist_conj_conj
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_c1.hex_d6.Thm_GlobalTheory_NormSum_UnramHecke_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a7.hex_3a.Thm_GlobalTheory_RatRow_conj_conj
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_06.hex_f0.Thm_GlobalTheory_SmVec_GelfScalar_LinAdjOn_comp
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_SphJet_LowData_finiteDimensional
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj
import Theorems.hex_a5.hex_bb.Thm_GlobalTheory_TypeSum_IsAvg_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory ComplexConjugate
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CapOrth GlobalTheory.LevelTypeProj GlobalTheory.PRep
  GlobalTheory.CuspRep.LocEx PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.PrAdm
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N : ℕ}
variable {W : Submodule ℂ (Sm E N)} (h : ∀ φ ∈ W, MemL2Quotient (latticeGL E N) (Measure.haar : Measure (GA E N)) φ.1)
namespace PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
theorem _root_.solution (hinj : ∀ x ∈ W, cls h x = 0 → x = 0) (S : Submodule ℂ (Sm E N)) [FiniteDimensional ℂ S]
    (hS : S ≤ W) (f : Sm E N → ℂ) (hadd : ∀ x ∈ S, ∀ y ∈ S, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℂ), ∀ x ∈ S, f (c • x) = conj c * f x) :
    ∃ a ∈ S, ∀ u ∈ S, f u = inner ℂ (cls h u) (cls h a) := by
  let T : S →ₗ[ℂ] L2 (latticeGL E N) (Measure.haar : Measure (GA E N)) :=
    (toL2ₗ _ W h).comp (Submodule.inclusion hS)
  have hT : Function.Injective T := (injective_iff_map_eq_zero _).2 fun x e => by
    have e' : cls h x.1 = 0 := by rw [cls_mk h (hS x.2)]; exact e
    exact Subtype.ext (hinj _ (hS x.2) e')
  have hTc : ∀ x : S, T x = cls h x.1 := fun x => (cls_mk h (hS x.2)).symm
  let e := LinearEquiv.ofInjective T hT
  have : FiniteDimensional ℂ (LinearMap.range T) := LinearEquiv.finiteDimensional e
  have : CompleteSpace (LinearMap.range T) := FiniteDimensional.complete ℂ _
  let g : LinearMap.range T →ₗ[ℂ] ℂ :=
    { toFun := fun m => conj (f (e.symm m).1)
      map_add' := fun m m' => by
        rw [map_add, Submodule.coe_add, hadd _ (e.symm m).2 _ (e.symm m').2, map_add]
      map_smul' := fun c m => by
        rw [map_smul, Submodule.coe_smul, hsmul c _ (e.symm m).2, map_mul, Complex.conj_conj]
        rfl }
  set t := (InnerProductSpace.toDual ℂ (LinearMap.range T)).symm (LinearMap.toContinuousLinearMap g) with ht
  refine ⟨(e.symm t).1, (e.symm t).2, fun u hu => ?_⟩
  have h1 : cls h (e.symm t).1 = (t : L2 (latticeGL E N) (Measure.haar : Measure (GA E N))) := by
    rw [← hTc]
    exact congrArg Subtype.val (e.apply_symm_apply t)
  have h2 : e.symm ⟨cls h u, ⟨u, hu⟩, hTc ⟨u, hu⟩⟩ = ⟨u, hu⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (hTc ⟨u, hu⟩).symm
  have h3 := InnerProductSpace.toDual_symm_apply (𝕜 := ℂ) (E := LinearMap.range T)
    (x := (⟨cls h u, ⟨u, hu⟩, hTc ⟨u, hu⟩⟩ : LinearMap.range T)) (y := LinearMap.toContinuousLinearMap g)
  rw [← ht] at h3
  change inner ℂ (t : L2 (latticeGL E N) (Measure.haar : Measure (GA E N))) (cls h u) = conj (f (e.symm _).1) at h3
  rw [h2] at h3
  rw [h1, ← inner_conj_symm, h3, Complex.conj_conj]
end PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.Leaf2Aux.Alg
