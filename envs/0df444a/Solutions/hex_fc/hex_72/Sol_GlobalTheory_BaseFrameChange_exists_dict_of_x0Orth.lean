-- Prove2me | solution 1 for GlobalTheory.BaseFrameChange.exists_dict_of_x0Orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:49:52.335355+00:00
-- url     : https://prove2.me/submissions/13615893-4d18-4301-9576-cbbf22fd9896

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_49.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_ReadQuot
import Definitions.hex_aa.hex_64.Def_Formalism_LocalToGlobal_ProjectiveLattices_VolProofs
import Definitions.hex_0b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameEqOrthonormalMulTriangular
import Definitions.hex_c3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameMulTriangularOrthonormal
import Definitions.hex_4c.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryExistsWithPrescribedParts
import Definitions.hex_a9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFinPartMat
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NegBaseElementImNegBaseEmbedding
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Definitions.hex_89.hex_bd.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_LocClauseOfUnifPlaces
import Definitions.hex_8e.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDictionaryCoreLawsBaseFrameChange
import Theorems.hex_85.hex_ed.Thm_GlobalTheory_BaseFrameChange_Orth_unit
import Theorems.hex_29.hex_16.Thm_GlobalTheory_BaseFrameChange_dictIsUnif_move
import Theorems.hex_06.hex_66.Thm_GlobalTheory_BaseFrameChange_orth_of_arch
import Theorems.hex_ee.hex_96.Thm_Formalism_L2_Pj_adelMeas_of_aut
import Theorems.hex_fd.hex_d7.Thm_Formalism_L2_Pj_aeDom_of
import Theorems.hex_78.hex_27.Thm_Formalism_L2_Pj_cusp_L2_of_measurable
import Theorems.hex_66.hex_0d.Thm_Formalism_L2_Pj_dict_dom_of
import Theorems.hex_09.hex_db.Thm_Formalism_L2_Pj_l2Def_of_cusp
import Theorems.hex_4d.hex_ff.Thm_Formalism_L2_Pj_volPair_of_tie
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_0b.hex_eb.Thm_GlobalTheory_DictLocTest_locClause_of_unif_places
import Theorems.hex_ae.hex_94.Thm_GlobalTheory_LevelOpen_level_mem_nhds
import Theorems.hex_9e.hex_7b.Thm_GlobalTheory_OneEmbeddingProbe_adelAut_of_dominant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.BaseFrameChange
variable {D : D7} {r : ℕ} {Comp : Type}
set_option maxHeartbeats 1000000
namespace GlobalTheory.BaseFrameChange
theorem _root_.solution : ∀ (D : D7) (T : CoreJ D) (x₀ : ℕ → (T.Q.c.F →+* ℂ) → (D.host.E →+* ℂ) → Matrix (Fin D.R.r) (Fin D.R.r) ℂ), VolTieG D → LawsJ T → LawsCore T.toCore → (∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → ∀ k, IsOrthogonalFrame ((T.U j σ).X k) (x₀ j σ)) → ∃ dict, LawsJ (reCore T dict T.mu T.chiW x₀ T.cE) ∧ LawsCore (reCore T dict T.mu T.chiW x₀ T.cE).toCore := by
  intro D T x₀ hv hJ hC hx
  have ho : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → ∀ g, Orth ((T.U j σ).X (T.dict j σ g).1) (T.dict j σ g).2 := by
    intro j hj σ hσ g
    obtain ⟨hr, n, e, F, ik, φ, th, -, -, hth, -, hL⟩ := hJ.adPin j hj σ hσ
    obtain ⟨_, hW⟩ := hJ.modelW j hj σ hσ
    obtain ⟨γ, -, -, -, h3⟩ := hL g
    exact orth_of_arch (hr := hr) (hW _) (hth _) (hJ.familyUniformisationBasePointOrthogonal j hj σ hσ _) h3
  have hd : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ → ∃ th hr, (∀ k τ, Formalism.MainNotions.StandardLattice.IsInfEmb τ.1 (th k τ)) ∧
      DictIsUnif (T.V j σ) (moveDict (T.dict j σ) (T.x₀ j σ) (x₀ j σ)) (T.Kf j σ) th hr := by
    intro j hj σ hσ
    obtain ⟨th, hr, hth, h⟩ := hJ.dictU j hj σ hσ
    obtain ⟨_, hW⟩ := hJ.modelW j hj σ hσ
    exact ⟨th, hr, hth, dictIsUnif_move hth h hW (ho j hj σ hσ) (hJ.familyUniformisationBasePointOrthogonal j hj σ hσ) (hx j hj σ hσ)⟩
  have hm : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ →
      MuUnit (T.V j σ) (moveDict (T.dict j σ) (T.x₀ j σ) (x₀ j σ)) (T.mu j σ) := by
    intro j hj σ hσ
    obtain ⟨h1, h2, h3, -⟩ := hJ.muUnit j hj σ hσ
    exact ⟨h1, h2, h3, fun g => ((ho j hj σ hσ g).pass (hJ.familyUniformisationBasePointOrthogonal j hj σ hσ _) (hx j hj σ hσ _)).unit⟩
  have hA : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ →
      AdelAut (T.V j σ) (moveDict (T.dict j σ) (T.x₀ j σ) (x₀ j σ)) (T.mu j σ) := by
    intro j hj σ hσ
    obtain ⟨th, hr, hth, h⟩ := hd j hj σ hσ
    have hK := hJ.levelK j hj σ hσ
    exact GlobalTheory.OneEmbeddingProbe.adelAut_of_dominant (T.U j σ) (hJ.chiTriv j hj σ hσ) h (hm j hj σ hσ)
      (hJ.muCont j hj σ hσ) (GlobalTheory.DictLocTest.locClause_of_unif_places h (fun k hk => ((hK k).1 hk).1)
        (GlobalTheory.LevelOpen.level_mem_nhds D _ _ _ (Nat.mul_pos (D.host.g_prime 0).pos (D.host.g_prime 1).pos) hK)
        fun k τ => ⟨τ.1, hth k τ⟩)
  have hL : ∀ j, InR D j → ∀ σ, GoodEmb T.Q.c σ →
      CuspL2 (T.U j) σ (T.V j σ) (moveDict (T.dict j σ) (T.x₀ j σ) (x₀ j σ)) (T.mu j σ) := by
    intro j hj σ hσ
    obtain ⟨th, hr, hth, h⟩ := hd j hj σ hσ
    exact cusp_L2_of_measurable hσ (dict_dom_of h) (hm j hj σ hσ) (adelMeas_of_aut _ _ (hA j hj σ hσ))
  have hM : LawsM (reCore T (fun j σ => moveDict (T.dict j σ) (T.x₀ j σ) (x₀ j σ)) T.mu T.chiW x₀ T.cE).toCore :=
    { hJ.toLawsM with
      dictU := hd
      muUnit := hm
      cuspidalL2Subspace := hL
      l2Def := fun j hj σ hσ => by
        obtain ⟨th, hr, hth, h⟩ := hd j hj σ hσ
        refine l2Def_of_cusp hσ (hJ.supDef j hj) (aeDom_of (hA j hj σ hσ) (hJ.finVol j hj σ hσ)
          (volPair_of_tie hv _ ?_) (hm j hj σ hσ) h) (hL j hj σ hσ)
        rw [hJ.spaceW j hj σ hσ]
        exact D.sp.W_sig j }
  refine ⟨_, ⟨hM, hJ.cUnit, hJ.muVal, hJ.muConj, hJ.intAll, hJ.modelW, hx, hJ.kfHalf, fun j hj σ hσ => ?_⟩,
    ⟨hM, hC.cuspMul, hC.latZ, hC.cuNe, hC.expo⟩⟩
  obtain ⟨hr, n, e, F, ik, φ, th, h1, h2, hth, h3, h4⟩ := hJ.adPin j hj σ hσ
  refine ⟨hr, n, e, F, ik, φ, th, h1, h2, hth, h3, fun g => ?_⟩
  obtain ⟨γ, k1, k2, k3, k4⟩ := h4 g
  refine ⟨γ, k1, k2, k3, fun τ => ?_⟩
  show mat (T.dict j σ g).2 τ * ((T.x₀ j σ τ.1)⁻¹ * x₀ j σ τ.1) = _
  rw [k4 τ, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_of_x0Orth (hJ.familyUniformisationBasePointOrthogonal j hj σ hσ _) τ)]
  rfl
end GlobalTheory.BaseFrameChange
