-- Prove2me | solution 2 for GlobalTheory.ExtCore.exists_coreJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:03:41.817897+00:00
-- url     : https://prove2.me/submissions/d2fe6a86-9b89-4a14-a747-2c86b1956c65

import Mathlib
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_MarkSpec
import Definitions.hex_12.hex_99.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_Hat1
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_60.hex_4d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComponentWModel
import Definitions.hex_2a.hex_85.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormLaws
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_5c.hex_72.Def_Formalism_LocalToGlobal_ProjectiveLattices_DatProofs
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_74.hex_93.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspFormsDominantWeightFiniteDimensional
import Definitions.hex_e7.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegrality
import Definitions.hex_1d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntAll
import Definitions.hex_ca.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralAlgebraicFramedPointExists
import Definitions.hex_e8.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReadingLinearIndependentAndInjective
import Definitions.hex_fd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LevelGoodAndSign
import Definitions.hex_90.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrimeOfBetween
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ConjEquivApply
import Definitions.hex_57.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NegIndexTransposeOfHasSignature
import Definitions.hex_1d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CuspL2AndDefinite
import Definitions.hex_80.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatticeEmbeddingTraceFormStatement
import Definitions.hex_f9.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnfNonemptyFrame
import Definitions.hex_11.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NormEmbeddingHostFormConstantEq
import Theorems.hex_da.hex_11.Thm_GlobalTheory_ExtCore_norm_embedding_hostFormConstant_eq
import Theorems.hex_c4.hex_1a.Thm_GlobalTheory_ExtCore_muVal_mul
import Theorems.hex_68.hex_92.Thm_GlobalTheory_ExtCore_exists_latEmb
import Theorems.hex_2e.hex_a4.Thm_Formalism_L2_PjFree_cuspFD_ofPj
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_e3.hex_5f.Thm_Formalism_L2_PjFree_mem_cusp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_4f.Thm_Formalism_L2_Pj_cusp_mul_of_M5
import Theorems.hex_43.hex_26.Thm_Formalism_L2_Pj_finVol_alt
import Theorems.hex_aa.hex_20.Thm_Formalism_L2_Pj_mem_cusp
import Theorems.hex_30.hex_99.Thm_Formalism_L2_Pj_supDef_of
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_1b.hex_09.Thm_GlobalTheory_CuspCentre_latZ
import Theorems.hex_20.hex_2e.Thm_GlobalTheory_CuspSqInt_cusp_l2_and_definite
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_4f.hex_c7.Thm_GlobalTheory_Frames_algebraic_laws
import Theorems.hex_84.hex_94.Thm_GlobalTheory_Frames_allTest_of_secBaseChange
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_86.hex_48.Thm_GlobalTheory_IntegralFrames_intAll
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_5c.hex_b8.Thm_GlobalTheory_LevelHalf_half_eq_prod
import Theorems.hex_2f.hex_34.Thm_GlobalTheory_LevelHalf_kfHalf_record
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_11.hex_62.Thm_GlobalTheory_RecDict_exists_isLevelK
import Theorems.hex_15.hex_4b.Thm_GlobalTheory_RecDict_level_good_and_sign
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_f6.hex_f1.Thm_GlobalTheory_T_lattice_embedding_trace_form
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e5.hex_e0.Thm_GlobalTheory_cuspForms_finiteDimensional_of_isUnf
import Theorems.hex_3c.hex_78.Thm_GlobalTheory_exists_unf_nonempty_frame
import Theorems.hex_da.hex_51.Thm_GlobalTheory_integralAlgebraicFramedPoint_exists
import Theorems.hex_93.hex_1d.Thm_GlobalTheory_reading_linearIndependent_and_injective
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_4a.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_FD_siegelSpaceAlgebra_holds
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi
open scoped TensorProduct Topology
open GlobalTheory.RecDict
open GlobalTheory GlobalTheory.ExtCore
set_option maxHeartbeats 1000000
namespace GlobalTheory.ExtCore
theorem _root_.solution : PartI → N1ab → N1c → ThetaUnifAV → Out.Laws → Out.Laws2 → GlobalTheory.Published.HasseNormSt → ∀ (D : D7) (Q : Par D), Q.Pins → (∀ j, 1 ≤ (Q.Dw j).p + (Q.Dw j).q) → VolTieG D → ∀ (chiW : ℕ → (Q.c.F →+* ℂ) → (AE D)ˣ →* Circle) (mu : ∀ j, (Q.c.F →+* ℂ) → GA D (D.sp.W j) → ℂ), (∀ j, InR D j → ∀ σ, GoodEmb Q.c σ → MuVal (D.sp.W j) (chiW j σ) (mu j σ) ∧ (∀ γ ∈ GQ (D.sp.W j), mu j σ γ = 1) ∧ Continuous (mu j σ) ∧ MuConj Q.c.F.val.toRingHom σ (chiW j Q.c.F.val.toRingHom) (chiW j σ)) → ∃ T : CoreJ D, LawsJ T ∧ LawsCore T.toCore ∧ T.Q = Q ∧ HEq T.chiW chiW := by
  intro hI hA hC hTh hL hL2 hH D Q hQ hpq hV chiW mu hmu
  have hB := hL.secBaseChange
  have hT := hL2.secTwist
  have h0 : GoodEmb Q.c Q.c.F.val.toRingHom := rfl
  have h1 : InR D 1 := ⟨le_rfl, by have := D.R.two_le_m; omega⟩
  obtain ⟨hgood, -, -⟩ := GlobalTheory.RecDict.level_good_and_sign D Q hQ
  obtain ⟨pb, hpb⟩ := GlobalTheory.LevelHalf.half_eq_prod D Q hQ
  choose ι hι using exists_latEmb D Q hQ
  choose Kf hKf _hKf' using fun j => GlobalTheory.RecDict.exists_isLevelK D (D.sp.W j) (D.host.g 0 * D.host.g 1)
  have hpk := fun j (hj : InR D j) σ (hσ : GoodEmb Q.c σ) =>
    GlobalTheory.T.lattice_embedding_trace_form hI hA hC hTh hL hL2 hH D Q hQ hpq j hj σ hσ _ (hι j hj).1 (hι j hj).2.2 (Kf j) (hKf j)
  have hne : Nonempty (Data D.host.E D.R.r) := by
    obtain ⟨U, dict, -⟩ := hpk 1 h1 _ h0
    exact ⟨U.X (dict 1).1⟩
  have hall : ∀ j (σ : Q.c.F →+* ℂ), ∃ (U : Unf (Q.Xo j) Q.c σ D.R.r)
      (dict : GA D (D.sp.W j) → Σ k, Frame (U.X k).Ψ D.R.r)
      (x₀ : (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ), ∀ hj : InR D j, GoodEmb Q.c σ →
      ∃ th : ∀ k, (U.X k).Ψ → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ),
      IsUnf U ∧ (∀ k la γ, (U.X k).χ la γ = 1) ∧ (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧ DictIsUnif (D.sp.W j) dict (Kf j) th (D.sp.W_rank j hj.1 hj.2) ∧ (∀ g τ i, ‖dmin (U.X (dict g).1).Gm (dict g).2 τ i‖ = 1) ∧ (∀ g₀ : GA D (D.sp.W j), ∃ N ∈ 𝓝 g₀, ∃ (k : _) (x : GA D (D.sp.W j) → Frame (U.X k).Ψ _), ContinuousOn x N ∧ ∀ g ∈ N, x g ∈ (U.X k).dom ∧ ∃ γ ∈ (U.X k).Γ, dict g = ⟨k, lact γ (x g)⟩) ∧ (∀ k, ModelW (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) (U.X k) ∧ IsOrthogonalFrame (U.X k) x₀) ∧ FJ.LatZ U.X (WeightFamilies.rho D j) ∧ FJ.CuNeF U.X (WeightFamilies.rho D j) ∧ FJ.ExpoMatch U.X 1 (WeightFamilies.rho D j) (D.host.g 0 * D.host.g 1) ∧ ∃ (g : ℕ) (e : Fin g ≃ Σ τ : D.host.E →+* ℂ, Fin ((Q.Dw j).mult τ)) (F : FamilyUnif (Q.Xo j) (σ.comp (IntermediateField.inclusion Q.c.le).toRingHom) (fun i => relab Q.c σ (e i).1)) (ik : U.Comp → Fin F.n) (φ : ∀ k, (F.Di (ik k)).La ≃ₗ[𝓞 D.host.E] (U.X k).Λ), DictLat U (D.sp.W j) (D.sp.W_rank j hj.1 hj.2) dict (LinearMap.funLeft (𝓞 D.host.E) D.host.E (Fin.cast (D.sp.W_rank j hj.1 hj.2)) ∘ₗ ι j) e F ik φ th x₀ := by
    intro j σ
    by_cases h : InR D j ∧ GoodEmb Q.c σ
    · obtain ⟨U, dict, x₀, h'⟩ := hpk j h.1 σ h.2
      exact ⟨U, dict, x₀, fun _ _ => h'⟩
    · obtain ⟨U, ⟨p⟩⟩ := GlobalTheory.exists_unf_nonempty_frame hC hT D Q hpq hne j σ
      exact ⟨U, fun _ => p, fun _ => 1, fun hj hσ => absurd ⟨hj, hσ⟩ h⟩
  choose U dict x₀ th hunf hchi hth hdict hunit hloc hmod hlatZ hcu hexpo hpin using hall
  have hmuU : ∀ j, InR D j → ∀ σ, GoodEmb Q.c σ → MuUnit (D.sp.W j) (dict j σ) (mu j σ) := fun j hj σ hσ =>
    ⟨muVal_mul (hmu j hj σ hσ).1, (hmu j hj σ hσ).1.norm, (hmu j hj σ hσ).2.1, hunit j σ hj hσ⟩
  have hsup : ∀ j, InR D j → SupDef (Q.Xo j) Q.c (U j) := fun j hj =>
    supDef_of _ _ _ fun a n _ σ hσ f hf hz =>
      (GlobalTheory.reading_linearIndependent_and_injective hB _ _ _ _ (Q.Xo j) Q.c σ _
        (Formalism.L2.PjFree.Unf.ofPj (U j σ)) ((Formalism.L2.PjFree.isUnf_ofPj _).2 (hunf j σ hj hσ)) a n).2 f
        ((mem_cusp _ _ _ _ _ _).1 hf).1 hz
  have hsq := fun j (hj : InR D j) σ (hσ : GoodEmb Q.c σ) =>
    GlobalTheory.CuspSqInt.cusp_l2_and_definite D _ _ _ (Q.Xo j) Q.c _ (U j) σ (D.sp.W j) (dict j σ) (mu j σ) (Kf j)
      (th j σ hj hσ) _ hV (D.sp.W_sig j) hσ (hchi j σ hj hσ) (hdict j σ hj hσ) (hmuU j hj σ hσ)
      (hmu j hj σ hσ).2.2.1 (hloc j σ hj hσ) (hsup j hj)
  have halg := fun j => GlobalTheory.Frames.algebraic_laws hB _ _ _ _ (Q.Xo j) Q.c
  let T : CoreJ D :=
    { Q := Q, U := U, V := fun j _ => D.sp.W j, dict := dict, mu := mu, Kf := fun j _ => Kf j, pb := pb,
      cE := fun _ _ _ => 1, chiW := chiW, x₀ := x₀, iota := ι }
  have hM : LawsM T.toCore :=
    { pins := hQ
      half := hpb
      evalWD := fun j _ => (halg j).2.2.1
      unf := fun j hj σ hσ => hunf j σ hj hσ
      unTest := fun j _ σ _ k x =>
        haveI : IsReduced (CAt σ) := inferInstanceAs (IsReduced ℂ)
        GlobalTheory.Frames.allTest_of_secBaseChange hB _ _ _ _ (Q.Xo j) Q.c (CAt σ) ((U j σ).un k x)
      chiTriv := fun j hj σ hσ _ _ _ k γ _ => hchi j σ hj hσ k _ γ
      dictU := fun j hj σ hσ => ⟨th j σ hj hσ, _, hth j σ hj hσ, hdict j σ hj hσ⟩
      spaceW := fun _ _ _ _ => rfl
      levelK := fun j _ _ _ => hKf j
      xiAbs := fun j hj σ hσ k τ =>
        (congrArg (fun z => ‖τ z‖) (hmod j σ hj hσ k).1.2).trans (by rw [map_neg, norm_neg]; exact norm_embedding_hostFormConstant_eq D τ)
      muUnit := hmuU
      muCont := fun j hj σ hσ => (hmu j hj σ hσ).2.2.1
      finVol := fun j _ _ _ => finVol_alt hV j
      cuspFD := fun j hj => (Formalism.L2.PjFree.cuspFD_ofPj (U j)).1
        (GlobalTheory.cuspForms_finiteDimensional_of_isUnf hB _ _ _ _ (Q.Xo j) Q.c _
          (fun σ => Formalism.L2.PjFree.Unf.ofPj (U j σ)) _ h0 ((Formalism.L2.PjFree.isUnf_ofPj _).2 (hunf j _ hj h0)))
      supDef := hsup
      cuspidalL2Subspace := fun j hj σ hσ => (hsq j hj σ hσ).choose
      l2Def := fun j hj σ hσ => (hsq j hj σ hσ).choose_spec
      unitIndep := fun j _ => (halg j).2.2.2.2.2.1
      ptNe := fun j _ =>
        GlobalTheory.integralAlgebraicFramedPoint_exists hI hA hC hB hT _ _ _ _ (Q.Xo j) Q.c (hpq j) hgood }
  refine ⟨T, ?_, ?_, rfl, HEq.rfl⟩
  · exact
      { toLawsM := hM
        cUnit := fun _ _ _ _ _ => norm_one
        muVal := fun j hj σ hσ => (hmu j hj σ hσ).1
        muConj := fun j hj σ hσ => (hmu j hj σ hσ).2.2.2
        intAll := fun j _ => GlobalTheory.IntegralFrames.intAll hI hA hB hT _ _ _ _ (Q.Xo j) Q.c (hpq j) hgood
        modelW := fun j hj σ hσ => ⟨_, fun k => (hmod j σ hj hσ k).1⟩
        familyUniformisationBasePointOrthogonal := fun j hj σ hσ k => (hmod j σ hj hσ k).2
        kfHalf := fun j _ _ _ => GlobalTheory.LevelHalf.kfHalf_record D Q hQ j (Kf j) (hKf j)
        adPin := fun j hj σ hσ => by
          obtain ⟨g, e, F, ik, φ, h⟩ := hpin j σ hj hσ
          exact ⟨D.sp.W_rank j hj.1 hj.2, g, e, F, ik, φ, th j σ hj hσ, (hι j hj).1, (hι j hj).2.1,
            hth j σ hj hσ, h⟩ }
  · exact
      { toLawsM := hM
        cuspMul := fun j _ => cusp_mul_of_M5 siegelSpaceAlgebra_holds (U j)
        latZ := fun j hj => hlatZ j _ hj h0
        cuNe := fun j hj => hcu j _ hj h0
        expo := fun j hj => hexpo j _ hj h0 }
end GlobalTheory.ExtCore
