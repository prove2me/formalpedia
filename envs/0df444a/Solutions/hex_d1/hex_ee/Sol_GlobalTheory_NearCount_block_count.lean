-- Prove2me | solution 1 for GlobalTheory.NearCount.block_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:44:52.718577+00:00
-- url     : https://prove2.me/submissions/e0c35da6-4a2e-40d7-a261-80e656c5d874

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_89.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SubquotientSizeInequality
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_2d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointRationalEquivariance
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalLatticeFiltrationSizeProperties
import Definitions.hex_84.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CanonicalFlagExistsUniqueSemistable
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_05.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSizeEqLeast
import Definitions.hex_f9.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAndNcardLeProdOfLevels
import Definitions.hex_54.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PackingGeometricMeanSubspaces
import Definitions.hex_84.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRealSubmoduleBlockFinrankLe
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSubmoduleSkewBlockFinrankLe
import Definitions.hex_46.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StarProjectionInfOrthogonalEqOfMemOrthogonal
import Definitions.hex_10.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFramesSubspace
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LoweringDifferenceOfIsometries
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdFirstBlocksByLayers
import Definitions.hex_08.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerAddInnerEqZeroSpan
import Definitions.hex_1d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PowLePowRatio
import Theorems.hex_c6.hex_05.Thm_GlobalTheory_NearCount_norm_opJ
import Theorems.hex_ef.hex_14.Thm_GlobalTheory_NearCount_finrank_piece
import Theorems.hex_31.hex_cd.Thm_GlobalTheory_NearCount_op_sub
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_NearCount_finrank_sp
import Theorems.hex_35.hex_61.Thm_GlobalTheory_NearCount_sp_mono
import Theorems.hex_30.hex_23.Thm_GlobalTheory_NearCount_op_mem
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_NearCount_sp_orth
import Theorems.hex_47.hex_42.Thm_GlobalTheory_NearCount_sp_skew
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e4.hex_4d.Thm_Formalism_HN_PlaceDecomposition_finrank_piece
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_34.hex_b0.Thm_GlobalTheory_Count_FrameMajorant_frames_give_majorants
import Theorems.hex_69.hex_36.Thm_GlobalTheory_Count_FrameMajorant_frm_unit
import Theorems.hex_95.hex_1f.Thm_GlobalTheory_PointFlag_frm_unit
import Theorems.hex_7e.hex_e7.Thm_GlobalTheory_PointLattice_lamX_selfDual
import Theorems.hex_fa.hex_f7.Thm_GlobalTheory_SizeSubToQuot_size_ineq_sub_to_quot
import Theorems.hex_83.hex_4b.Thm_GlobalTheory_exists_real_submodule_block_finrank_le
import Theorems.hex_57.hex_39.Thm_GlobalTheory_exists_submodule_skew_block_finrank_le
import Theorems.hex_3a.hex_b4.Thm_GlobalTheory_infDist_le_norm_block_mul
import Theorems.hex_e9.hex_1a.Thm_GlobalTheory_lowering_difference_of_isometries
import Theorems.hex_e4.hex_b3.Thm_GlobalTheory_packing_geometric_mean_subspaces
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open GlobalTheory.IndefiniteRowSideFullHecke.SubquotientSizeInequality
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.NearCount
variable (I : AutInst) (x : I.GA)
namespace GlobalTheory.NearCount
theorem _root_.solution (a : ℕ) (G : ℕ → Submodule (𝓞 I.E) (Fin I.n → I.E)) (h0 : G 0 = ⊥)
    (hmono : Monotone G) (hsat : ∀ p, IsSat (Formalism.HermitianLatticesTheory.realize (bas I) (frm I x)) (lamX I x) (G p))
    (hperp : ∀ p ≤ 2 * a + 1, ∀ y, y ∈ G (2 * a + 1 - p) ↔ y ∈ G (2 * a + 1) ∧ ∀ s ∈ G p, hf I s y = 0)
    (hrk : ∀ p ≤ 2 * a + 1, rkK (G (2 * a + 1 - p)) + rkK (G p) = I.n)
    (q p : ℕ) (hqp : q < p) (hle : q + p ≤ 2 * a) (lo hi : ℝ) (hlo0 : 0 < lo) (hhi0 : 0 < hi)
    (hlo : ∀ N, G q < N → N ≤ lamX I x → lo ≤ sizeQ (bas I) (frm I x) N (G q))
    (hhi : G (p + 1) ≠ ⊥ → largestSize (bas I) (frm I x) (G (p + 1)) ≤ hi)
    (de : ℝ) (hde : 0 < de) (T : Finset (Matrix (Fin I.n) (Fin I.n) I.E))
    (hT : (↑T : Set _) ⊆ lowSet I x a G de)
    (hlev : ∀ γ ∈ T, ∀ γ' ∈ T, ∀ q' p' : ℕ, q' < p' → q' + p' ≤ 2 * a → p' - q' < p - q →
      ∀ y ∈ G (p' + 1), (γ - γ') *ᵥ y ∈ G q')
    (hsep : ∀ γ ∈ T, ∀ γ' ∈ T, (∀ y ∈ G (p + 1), (γ - γ') *ᵥ y ∈ G q) → γ = γ') :
    (T.card : ℝ) ≤ (1 + 2 * (2 * de) / (lo / hi)) ^ (dimB I a G q p * I.f) := by
  have := I.cm.cmUnram.1
  rcases T.eq_empty_or_nonempty with rfl | ⟨γ₀, hγ₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]; positivity
  have hadj := fun γ (hγ : γ ∈ T) γ' (hγ' : γ' ∈ T) =>
    GlobalTheory.lowering_difference_of_isometries I.E (𝓞 I.E) I.n I.J I.J_herm a G h0 hmono hperp γ γ' (hT hγ).1 (hT hγ').1
      (hT hγ).2.1 (hT hγ').2.1 (p - q) (by omega) (hlev γ hγ γ' hγ')
  have horth : ∀ i k, i + k ≤ 2 * a + 1 → ∀ s ∈ G i, ∀ y ∈ G k, hf I s y = 0 := fun i k h s hs y hy =>
    ((hperp i (by omega) y).1 (hmono (by omega) hy)).2 s hs
  let E := fun w => sp I x w (G (p + 1)) ⊓ (sp I x w (G p))ᗮ
  let E' := fun w => sp I x w (G (2 * a - q + 1)) ⊓ (sp I x w (G (2 * a - q)))ᗮ
  have hE : ∀ w r, Module.finrank ℂ ↥(sp I x w (G (r + 1)) ⊓ (sp I x w (G r))ᗮ) = rho I G r := by
    intro w r
    rw [finrank_piece (sp_mono I x w (hmono (Nat.le_succ r))), finrank_sp, finrank_sp, rho]
  let blk := fun w (φ : Matrix (Fin I.n) (Fin I.n) I.E) =>
    (E' w).starProjection ∘L (sg I w ∘L op I x w φ) ∘L (E w).starProjection
  have hsub : ∀ w φ ψ, blk w φ - blk w ψ = blk w (φ - ψ) := by
    intro w φ ψ
    simp only [blk, op_sub, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  have hU : ∀ w, ∃ U : Submodule ℝ (Hn I.n →L[ℂ] Hn I.n), Module.finrank ℝ U ≤ dimB I a G q p ∧
      ∀ γ ∈ T, blk w (γ - γ₀) ∈ U := by
    intro w
    by_cases h : q + p = 2 * a
    · obtain ⟨U, h1, h2⟩ := GlobalTheory.exists_submodule_skew_block_finrank_le I.n (E w)
      refine ⟨U, by rw [dimB, if_pos h, ← hE w p]; exact h1, fun γ hγ => ?_⟩
      have hp : 2 * a - q = p := by omega
      simp only [blk, E', hp]
      refine h2 _ fun u hu z hz => sp_skew I x w _ (A := G (p + 1)) ?_ u hu.1 z hz.1
      exact fun s hs y hy => (hadj γ hγ γ₀ hγ₀).2 p p (by omega) (by omega) (by omega) s hs y hy
    · obtain ⟨U, h1, h2⟩ := GlobalTheory.exists_real_submodule_block_finrank_le I.n (E w) (E' w)
      exact ⟨U, by rw [dimB, if_neg h, ← hE w p, ← hE w (2 * a - q)]; exact h1, fun γ _ => h2 _⟩
  choose U hU1 hU2 using hU
  have hnorm : ∀ w φ, ‖blk w φ‖ ≤ ‖op I x w φ‖ := by
    intro w φ
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u => ?_
    simp only [blk, ContinuousLinearMap.comp_apply]
    refine (Submodule.norm_starProjection_apply_le _ _).trans ?_
    rw [sg, norm_opJ]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le _ _) (norm_nonneg _))
  have hf' : Fintype.card (InfinitePlace I.E) = I.f := (FrameMajorant.frames_give_majorants I x).2.1
  have : FiniteDimensional ℝ (Hn I.n →L[ℂ] Hn I.n) := Module.Finite.trans ℂ _
  rw [← hf']
  refine GlobalTheory.packing_geometric_mean_subspaces (InfinitePlace I.E) (Hn I.n →L[ℂ] Hn I.n) U _ hU1 _ T
    (fun γ w => blk w (γ - γ₀)) (lo / hi) (2 * de) (div_pos hlo0 hhi0) (by positivity) ?_ ?_
  · intro γ hγ w
    refine ⟨hU2 w γ hγ, (hnorm w _).trans ?_⟩
    have : γ - γ₀ = (γ - 1) - (γ₀ - 1) := by abel
    rw [this, op_sub]
    have h1 := (hT hγ).2.2 w
    have h2 := (hT hγ₀).2.2 w
    exact (norm_sub_le _ _).trans (by linarith)
  · intro γ hγ γ' hγ' hne
    have hex : ∃ y ∈ G (p + 1), (γ - γ') *ᵥ y ∉ G q := by
      by_contra hcon
      push Not at hcon
      exact hne (hsep γ hγ γ' hγ' hcon)
    have hD := (hadj γ hγ γ' hγ').1
    have hA : ∀ y ∈ G (p + 1), (γ - γ') *ᵥ y ∈ G (q + 1) := fun y hy => by
      have := hD (p + 1) (by omega) y hy
      rwa [show p + 1 - (p - q) = q + 1 by omega] at this
    have hA' : ∀ y ∈ G p, (γ - γ') *ᵥ y ∈ G q := fun y hy => by
      have := hD p (by omega) y hy
      rwa [show p - (p - q) = q by omega] at this
    have hFG := (GlobalTheory.PointLattice.lamX_selfDual I x).2.1
    have hne0 : G (p + 1) ≠ ⊥ := by
      obtain ⟨y, hy, hy'⟩ := hex
      intro h
      rw [h, Submodule.mem_bot] at hy
      exact hy' (by rw [hy, Matrix.mulVec_zero]; exact zero_mem _)
    simp only [hsub, sub_sub_sub_cancel_right]
    refine GlobalTheory.SizeSubToQuot.size_ineq_sub_to_quot I.E I.n (frm I x) (FrameMajorant.frm_unit I x) (γ - γ') (G (p + 1)) (lamX I x)
      (G q) (Submodule.FG.of_le hFG (hsat _).1) hFG (hsat q) (fun y hy => (hsat _).1 (hA y hy)) hex lo hi hlo0
      hlo (hhi hne0) (fun w => ‖blk w (γ - γ')‖) (fun w => norm_nonneg _) fun w u hu => ?_
    refine GlobalTheory.infDist_le_norm_block_mul I.n (sp I x w (G (p + 1))) (sp I x w (G p)) (sp I x w (G (q + 1)))
      (sp I x w (G q)) (sp I x w (G (2 * a - q + 1))) (sp I x w (G (2 * a - q))) (sg I w)
      (op I x w (γ - γ')) (norm_opJ _) (sp_mono I x w (hmono (Nat.le_succ _)))
      (sp_mono I x w (hmono (Nat.le_succ _))) (sp_orth I x w (horth _ _ (by omega)))
      (sp_orth I x w (horth _ _ (by omega))) ?_ (op_mem I x w _ hA) (op_mem I x w _ hA') u hu
    rw [finrank_sp, finrank_sp, show 2 * a - q + 1 = 2 * a + 1 - q by omega]
    exact hrk q (by omega)
end GlobalTheory.NearCount
