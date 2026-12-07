-- Prove2me | solution 1 for GlobalTheory.PinnedClassSum.datEq_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:13:53.410598+00:00
-- url     : https://prove2.me/submissions/319ce53e-502f-4aad-8d55-a2a5661d6d58

import Mathlib
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfOnto
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_03.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCuspIsThClsDUnique
import Definitions.hex_72.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DatEqOfPhiHat
import Definitions.hex_2a.hex_53.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPsiTieOfValues
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Definitions.hex_c9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegral
import Definitions.hex_79.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFrameDeltaChange
import Definitions.hex_3f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastPosWtAOfPins
import Definitions.hex_59.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KapTopLastPosRun
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_d7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfForallAlgHom
import Definitions.hex_15.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EmbeddingsDifferOnInteger
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMUMatMove
import Definitions.hex_00.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmulEntry
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowZeroMulRightIff
import Definitions.hex_8b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitCOfCXiAt
import Definitions.hex_33.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDataLevelForms
import Theorems.hex_25.hex_6b.Thm_GlobalTheory_PinnedClassSum_natCast_mem_Mb
import Theorems.hex_67.hex_82.Thm_GlobalTheory_PinnedClassSum_exists_int_matrix
import Theorems.hex_fb.hex_1a.Thm_GlobalTheory_PinnedClassSum_exists_unitary_of_isometry
import Theorems.hex_e6.hex_72.Thm_GlobalTheory_PinnedClassSum_adjoint_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_3b.hex_67.Thm_GlobalTheory_AdjMove_redM_uMat_move
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a1.hex_4e.Thm_GlobalTheory_ClsVal_datEq_of_phiHat
import Theorems.hex_d8.hex_e1.Thm_GlobalTheory_DatumInverseCharacter_qRep_spec
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_26.hex_1d.Thm_GlobalTheory_IsoExt_exists_unitary_of_isometry
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_f2.hex_0c.Thm_GlobalTheory_LevelIsometry_exists_isometry_inducing
import Theorems.hex_5c.hex_f3.Thm_GlobalTheory_LevelQuotUnram_natCast_mem_Mb
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ea.hex_cf.Thm_GlobalTheory_T_adelicElementLattice_full_and_completion
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_86.hex_78.Thm_GlobalTheory_TwistDatumRight_omegaQ_mul_right
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_70.hex_a4.Thm_GlobalTheory_redM_adj_congr
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism Formalism.IndefR Formalism.IndefR.FWT Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.Datum
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinnedClassSum
open GlobalTheory.GeoLevel GlobalTheory.Member Formalism.L2.Host
variable {D : D7} {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H}
set_option maxHeartbeats 1000000
namespace GlobalTheory.PinnedClassSum
theorem _root_.solution (S T : HSp D) (βS : GL (Fin S.rank) (EAf D)) (βT : GL (Fin T.rank) (EAf D))
    {Λ : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)} (hβ : IsSDFrame T βT Λ 1) (e : AE D) {l : Level H}
    {Xo : Moduli Dw l} {c : Coeff l} (d : DeltaDat Xo c S.rank) (hd : d.IsLev)
    (io : Dw.La →ₗ[𝓞 D.host.E] (Fin T.rank → D.host.E)) (hι : IotaOK Dw T io) (Pg Q : Finset (Pl D.host.E))
    (hPg : ∀ P ∈ Pg, l.Mb ≤ P.asIdeal) (hQ : ∀ P ∈ Q, d.I ≤ P.asIdeal) (ch : ∀ P : Pl D.host.E, (kP P)ˣ →* ℂˣ)
    (φ : (Fin S.rank → LevQc Dw d.l₂) → c.F) (w : (Fin S.rank → LevQ Dw d.l₂) → c.F)
    (hw : ∀ q, d.eF (w q) = phiHat d.c₂ (fun x => d.eF (φ x)) q)
    (hint : ∀ x : Fin S.rank → Dw.La, IsIntM (uMat S T βS βT e fun b => io (x b)))
    (hφ : ∀ x : Fin S.rank → Dw.La, ((φ fun b => Submodule.Quotient.mk (x b) : c.F) : ℂ) =
      omegaK Pg (fun P => redM P (uMat S T βS βT e fun b => io (x b))) *
        omegaQ Q T.rank ch (-1) (fun P => redM P (uMat S T βS βT e fun b => io (x b))))
    (ψ : (LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d) →* c.Fˣ)
    (hψ : ∀ (k : LaI Xo c d ≃ₗ[𝓞 D.host.E] LaI Xo c d)
      (s : Dw.La →ₗ[𝓞 D.host.E] Dw.La) (u : GA D T) (U : Formalism.L2.Herm.intAf D.host.F D.host.E),
      (∀ a, (Submodule.Quotient.mk (s a) : LaI Xo c d) = k (Submodule.Quotient.mk a)) →
      (∀ a ∈ Mfr d.l₂ • (⊤ : Submodule (𝓞 D.host.E) Dw.La), ∃ w ∈ latGHat T 1,
        (finHom T u).1.mulVec (finVec T (io a)) - finVec T (io (s a)) = d.l₂.M • w) →
      unswap D U = (finHom T u).1.det → ∀ v : ∀ P : Q, (kP P.1)ˣ, (∀ P : Q, (v P : kP P.1) = resS D.host.F P.1 U) →
      (((ψ k : c.Fˣ) : c.F) : ℂ) = ∏ P : Q, ((ch P.1 (v P) : ℂˣ) : ℂ)) : GlobalTheory.ClsVal.DatEq d ψ w := by
  refine GlobalTheory.ClsVal.datEq_of_phiHat _ H Dw l Xo c _ d hd ψ φ w hw fun kI σq σc h1 h2 x => ?_
  obtain ⟨-, hM, -, hMb, -⟩ := hd
  have hM₂ : 0 < d.l₂.M := by have := d.l₂.three_le; omega
  obtain ⟨s, hν, hs, -⟩ := GlobalTheory.LevelIsometry.exists_isometry_inducing _ H Dw d.l₂ σq
  have hσ : ∀ a, σq (Submodule.Quotient.mk a) = Submodule.Quotient.mk (s.f d.l₂.M a) := fun a => (hs a).symm
  obtain ⟨u, hu, hus⟩ := exists_unitary_of_isometry T io hι s hν
  obtain ⟨y, hy, hdet⟩ := exists_int_matrix hβ hu
  have key := fun b => adjoint_eq (l := l) ⟨_, hM⟩ (hMb.le.trans Ideal.mul_le_left) s hν σq hσ (fun a => (h1 _ _ (hσ a)).1)
    (qRep (x b)) (qRep (σc.symm (x b))) fun q => by
      have := h2 (σc.symm (x b)) q
      rwa [LinearEquiv.apply_symm_apply] at this
  obtain ⟨X, e1, e2, hlow⟩ : ∃ X : Fin S.rank → Dw.La, ((fun b => σc.symm (x b)) = fun b => Submodule.Quotient.mk (X b)) ∧
      (x = fun b => Submodule.Quotient.mk (s.f d.l₂.M (X b))) ∧
      ∀ b, s.f d.l₂.M (X b) - X b ∈ Mfr l • (⊤ : Submodule (𝓞 D.host.E) Dw.La) :=
    ⟨fun b => qRep (σc.symm (x b)), funext fun b => (GlobalTheory.DatumInverseCharacter.qRep_spec _).symm, funext fun b =>
      (GlobalTheory.DatumInverseCharacter.qRep_spec _).symm.trans ((Submodule.Quotient.eq _).2 (key b).1), fun b => (key b).2⟩
  rw [e1]
  have hrange : (latG T 1 : Set (Fin T.rank → D.host.E)) = Set.range io := by
    rw [← hι.emb.2, LinearMap.coe_range]
  have hK : ∀ P ∈ Pg, redM P (uMat S T βS βT e fun b => io (X b)) =
      redM P (uMat S T βS βT e fun b => io (s.f d.l₂.M (X b))) := fun P hP =>
    GlobalTheory.redM_adj_congr D S T βS βT e _ io hint (Mfr l) P (fun a ha => by
      obtain ⟨t, ht, rfl⟩ := (Ideal.mem_map_iff_of_surjective (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) H.bar.surjective).1 ha
      exact ⟨t, hPg P hP ht, (star_star _).symm.trans (congrArg star (H.bar_eq t).symm)⟩) _ X hlow
  have hmove : ∀ P ∈ Q, redM P (uMat S T βS βT e fun b => io (X b)) =
      redM P (uMat S T βS βT e fun b => io (s.f d.l₂.M (X b))) * (Formalism.UG.bc (resS D.host.F P) y).1 := fun P hP =>
    GlobalTheory.AdjMove.redM_uMat_move D S T βS βT e _ io hint u y hy d.l₂.M P
      (hQ P hP (Ideal.mul_le_right (hMb.le (natCast_mem_Mb d.l₂)))) _ X fun b => by
        rw [← hrange, ← (GlobalTheory.T.adelicElementLattice_full_and_completion D T 1).2.2.2.2.1]
        exact hus _ hM₂ _
  have hval := hψ kI (s.f d.l₂.M) u y.1.det (fun a => (h1 _ _ (hσ a)).2.symm) (fun a _ => by
    obtain ⟨z, hz, ez⟩ := hus _ hM₂ a
    exact ⟨z, hz, sub_eq_iff_eq_add'.2 ez⟩) hdet
    (fun P => Matrix.GeneralLinearGroup.det (Formalism.UG.bc (resS D.host.F P.1) y))
    fun P => ((resS D.host.F P.1).map_det _).symm
  apply Subtype.ext
  rw [e2, IntermediateField.coe_mul, Units.val_inv_eq_inv_val, IntermediateField.coe_inv, hval, hφ, hφ,
    GlobalTheory.TwistDatumRight.omegaQ_mul_right D _ _ Q ch (fun P => Formalism.UG.bc (resS D.host.F P) y) _ _ hmove, Units.coe_prod, ← Finset.prod_coe_sort Q,
    mul_left_comm]
  congr 2
  unfold omegaK
  classical
  exact if_congr (forall₂_congr fun P hP => by beta_reduce; rw [hK P hP]) rfl rfl
end GlobalTheory.PinnedClassSum
