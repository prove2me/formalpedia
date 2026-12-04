-- Prove2me | solution 1 for GlobalTheory.RadCov.layer_covolume
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:29:56.35349+00:00
-- url     : https://prove2.me/submissions/2f7ce56c-d8c0-4c9e-8940-61256841d740

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumeLeProdLayersUnipotentStatement
import Definitions.hex_3c.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTraceOne
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_32.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSelfDualFlagOfSaturatedIsotropicFlagStatement
import Definitions.hex_6f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagPieceHeightsStatement
import Definitions.hex_00.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualHermitianFlagAtComplexEmbeddingStatement
import Definitions.hex_2f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexFlagAtEmbeddingFrameFinrankAndLowersStatement
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentRadicalEqLoweringStatement
import Definitions.hex_b8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinrankMatricesLoweringFiltrationByEqSuccAddStatement
import Definitions.hex_ab.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBlockFrameOfComplexFlagStatement
import Definitions.hex_74.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltrationStatement
import Definitions.hex_c1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealComplexSpanOrthonormalSkewFamilyStatement
import Definitions.hex_80.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLayerCoordsToBlocksStatement
import Definitions.hex_ee.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolumePiLatticeUnitaryCoordinatesStatement
import Definitions.hex_6d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HomLatticeCovolumeEmbeddingFamilyStatement
import Definitions.hex_f0.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBiorthogonalFrameOfSaturatedFlagStatement
import Definitions.hex_cd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BiorthogonalBlockFramesTriangularStatement
import Definitions.hex_7a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalBlockFrameLocalSplitStatement
import Definitions.hex_20.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrameStatement
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrimeStatement
import Definitions.hex_af.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ConjStableLatticeRealImagCovolumeLeStatement
import Definitions.hex_e9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ZlatticeCovolumeEqOfCoprimeScalarsStatement
import Definitions.hex_56.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryLeadingTermOfSkewLayerStatement
import Definitions.hex_77.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdjointMemAndExistsIntegralPointStatement
import Definitions.hex_3c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegralPointsAlgebraSubgroupStatement
import Definitions.hex_c4.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddingsMatchInfinitePlacesAutInstanceStatement
import Definitions.hex_40.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagUnipotentDimEqSumPairsStatement
import Definitions.hex_21.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdLayerHeightQuotientsEqSqStatement
import Definitions.hex_38.hex_39.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnipotentRadicalIntegralPointsCovolume
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_d3.hex_04.Thm_GlobalTheory_T_biorthogonal_block_frames_triangular
import Theorems.hex_b2.hex_99.Thm_GlobalTheory_T_complexFlagAtEmbeddingFrame_finrank_and_lowers
import Theorems.hex_ce.hex_01.Thm_GlobalTheory_T_covolume_pi_lattice_unitary_coordinates
import Theorems.hex_22.hex_9e.Thm_GlobalTheory_T_exists_unitary_layerCoords_to_blocks
import Theorems.hex_ad.hex_4c.Thm_GlobalTheory_T_height_flag_piece_triangular_frame
import Theorems.hex_54.hex_9b.Thm_GlobalTheory_T_homLatticeCovolume_embedding_family
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_T_rational_block_frame_local_split
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.mem_prodLpLattice
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.RadCov
namespace GlobalTheory.RadCov
theorem _root_.solution (E : Type) [Field E] [NumberField E] [StarRing E] (hE : IsTotallyComplex E)
    (ι : Type) [Fintype ι] (n m d : ℕ) (φ : ι → E →+* ℂ) (P : ι → Matrix (Fin n) (Fin n) ℂ)
    (X : InfinitePlace E → Matrix (Fin n) (Fin n) ℂ) (hX : PlaceMatch φ P X) (hP : ∀ v, IsUnit (P v))
    (F : ℕ → Submodule (𝓞 E) (Fin n → E)) (r : ℕ → ℕ) (T : ∀ b, Matrix (Fin n) (Fin (r b)) E)
    (T' : ∀ b, Matrix (Fin (r b)) (Fin n) E) (Λ : ∀ b, Submodule (𝓞 E) (Fin (r b) → E))
    (hT : Biorth r m T T') (hΛ : ∀ b, Submodule.IsLattice E (Λ b))
    (hF : ∀ k y, y ∈ F k ↔ ∀ b, T' b *ᵥ y ∈ Λ b ∧ (k ≤ b → T' b *ᵥ y = 0))
    (U : ι → ∀ b, Matrix (Fin n) (Fin (r b)) ℂ) (hU : ∀ v, Biorth r m (U v) (fun b => (U v b)ᴴ))
    (hW : ∀ v k y, y ∈ locFlag (φ v) (P v) F k ↔ ∀ b, k ≤ b → (U v b)ᴴ *ᵥ y = 0)
    (B : ι → Fin d → Matrix (Fin n) (Fin n) ℂ) (deg : Fin d → ℕ)
    (hB : ∀ v i k, (B v i * (B v k)ᴴ).trace = if i = k then 1 else 0)
    (hs : ∀ v c, lowers (locFlag (φ v) (P v) F) c = Submodule.span ℂ (B v '' {i | c ≤ deg i})) (c : ℕ)
    (L : Submodule ℤ (ι → {i : Fin d // deg i = c} → ℂ))
    (hL : ∀ z, z ∈ L ↔ ∃ Y ∈ lowers F c, ∀ v i,
      z v i = ((P v)⁻¹ * Y.map (φ v) * P v * (B v i.1)ᴴ).trace) :
    ∃ _ : DiscreteTopology L, IsZLattice ℝ L ∧ ZLattice.covolume L volume =
      ∏ b ∈ Finset.range m, Formalism.HermitianLatticesTheory.vInv E ^ (Formalism.HermitianLatticesTheory.fDeg E * (r b * r (b + c + 1))) *
        (pieceHt X F b ^ r (b + c + 1) / pieceHt X F (b + c + 1) ^ r b) := by
  classical
  obtain ⟨hloc, hrat⟩ := GlobalTheory.T.rational_block_frame_local_split E n m F r T T' Λ hT hΛ hF
  obtain ⟨hr1, hr2⟩ := hrat c
  choose Φ hΦ1 hΦ2 using fun v => GlobalTheory.T.exists_unitary_layerCoords_to_blocks n m d _ r (U v) (B v) deg (hU v) (hW v) (hB v) (hs v) c
  set G : ι → ∀ b, Matrix (Fin (r b)) (Fin (r b)) ℂ :=
    fun v b => (U v b)ᴴ * ((P v)⁻¹ * (T b).map (φ v)) with hG
  have hblk := fun v => GlobalTheory.T.biorthogonal_block_frames_triangular n m _ r _ (U v) _ _ (hloc (φ v) (P v) (hP v)).1 (hU v)
    (hloc (φ v) (P v) (hP v)).2 (hW v)
  have hinv : ∀ v b, (G v b)⁻¹ = (T' b).map (φ v) * P v * U v b :=
    fun v b => Matrix.inv_eq_right_inv ((hblk v).1 b)
  have hdet : ∀ v b, (G v b).det ≠ 0 := fun v b =>
    (Matrix.isUnit_det_of_right_inverse ((hblk v).1 b)).ne_zero
  have hkey : ∀ Y ∈ lowers F c, ∀ v (b : Fin m),
      Matrix.of (Φ v (fun i => ((P v)⁻¹ * Y.map (φ v) * P v * (B v i.1)ᴴ).trace) b) =
        G v b * (T' b * Y * T (b + c + 1)).map (φ v) * (G v (b + c + 1))⁻¹ := by
    intro Y hY v b
    have h1 := (GlobalTheory.T.complexFlagAtEmbeddingFrame_finrank_and_lowers E n (φ v) (P v) F (hP v)).2 c Y hY
    have hu := (Matrix.isUnit_iff_isUnit_det _).1 (hP v)
    rw [hΦ2 v _ h1, (hblk v).2 c _ h1, hinv, Matrix.map_mul, Matrix.map_mul]
    congr 2
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  let M : ∀ b : Fin m, Submodule ℤ (ι → Fin (r b) → Fin (r (b + c + 1)) → ℂ) := fun b =>
    { carrier := {z | ∃ Z : Matrix (Fin (r b)) (Fin (r (b + c + 1))) E, (∀ y ∈ Λ (b + c + 1), Z *ᵥ y ∈ Λ b) ∧
        ∀ v, Matrix.of (z v) = G v b * Z.map (φ v) * (G v (b + c + 1))⁻¹}
      zero_mem' := ⟨0, fun y _ => by simp, fun v => by
        rw [Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul]; rfl⟩
      add_mem' := by
        rintro z z' ⟨Z, h1, h2⟩ ⟨Z', h1', h2'⟩
        refine ⟨Z + Z', fun y hy => ?_, fun v => ?_⟩
        · rw [Matrix.add_mulVec]; exact add_mem (h1 y hy) (h1' y hy)
        · rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul, ← h2, ← h2']; rfl
      smul_mem' := by
        rintro k z ⟨Z, h1, h2⟩
        refine ⟨k • Z, fun y hy => ?_, fun v => ?_⟩
        · rw [Matrix.smul_mulVec]; exact zsmul_mem (h1 y hy) k
        · have : (k • Z).map (φ v) = k • Z.map (φ v) := by ext p q; simp
          rw [this, Matrix.mul_smul, Matrix.smul_mul, ← h2]; rfl }
  have hM := fun b : Fin m => GlobalTheory.T.homLatticeCovolume_embedding_family E hE ι φ hX.1 _ _ (Λ b) (Λ (b + c + 1)) (hΛ _) (hΛ _)
    (fun v => G v b) (fun v => G v (b + c + 1)) (fun v => hdet v _) (fun v => hdet v _) (M b)
    (fun z => Iff.rfl)
  obtain ⟨dL, lL, hcov⟩ := GlobalTheory.T.covolume_pi_lattice_unitary_coordinates ι {i : Fin d // deg i = c} (Fin m) (fun b => r b)
    (fun b => r (b + c + 1)) Φ hΦ1 M (fun b => (hM b).imp fun _ h => h.1) L (fun z => by
      rw [hL]
      constructor
      · rintro ⟨Y, hY, hz⟩ b
        refine ⟨_, hr1 Y hY b, fun v => ?_⟩
        rw [← hkey Y hY v b, ← funext (hz v)]
      · intro h
        choose Z hZ1 hZ2 using h
        obtain ⟨Y, hY, hYZ⟩ := hr2 Z hZ1
        refine ⟨Y, hY, fun v i => ?_⟩
        have e : z v = fun i => ((P v)⁻¹ * Y.map (φ v) * P v * (B v i.1)ᴴ).trace := by
          refine (Φ v).injective (funext fun b => Matrix.of.injective ?_)
          rw [hkey Y hY v b, hYZ b, ← hZ2 b v]
        exact congrFun e i)
  refine ⟨dL, lL, ?_⟩
  rw [hcov, Finset.prod_range]
  refine Finset.prod_congr rfl fun b _ => ?_
  obtain ⟨_, -, h⟩ := hM b
  have hv : 0 < Formalism.HermitianLatticesTheory.vInv E := by
    have : 0 < |(discr E : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero E)
    unfold Formalism.HermitianLatticesTheory.vInv
    positivity
  have hp := GlobalTheory.T.height_flag_piece_triangular_frame E hE ι n m φ P X hX hP F r T T' Λ hT hΛ hF U hU hW
  rw [h, hp, hp, div_mul_cancel_left₀ (pow_pos hv _).ne', mul_pow, ← pow_mul, inv_pow, mul_assoc,
    mul_assoc, div_eq_mul_inv]
end GlobalTheory.RadCov
