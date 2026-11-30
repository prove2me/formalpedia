-- Prove2me | solution 1 for GlobalTheory.AdelicUnimod.exists_char_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:03.477299+00:00
-- url     : https://prove2.me/submissions/423f6b10-762b-428e-ad7f-79631511c68c

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_79.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicUnitaryHaarBiInvariant
import Theorems.hex_58.hex_ad.Thm_GlobalTheory_AdelicUnimod_char_eq_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain Formalism.UG
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.AdelicUnimod
variable {A B : Type} [CommRing A] [CommRing B] {n : Type} [Fintype n] [DecidableEq n]
  {σ : A →+* A} {σ' : B →+* B} {J M : Matrix n n A}
namespace GlobalTheory.AdelicUnimod
theorem _root_.solution {π : A →+* B} (hπ : ∀ x, π (σ x) = σ' (π x)) (hs : Function.Surjective π) {e : A}
    (he : π e = 1) (hker : ∀ x, π x = 0 → e * x = 0) (hσe : σ e = e)
    (hσ : ∀ x, σ (σ x) = x) (hF : Framed σ J M) (hgen : Generic σ') (χ : UJ σ J →* ℝ≥0)
    (hχ : ∀ g g' : UJ σ J, mat g' * M = M * (mat g).map σ → χ g' = χ g) (g : UJ σ J) :
    ∃ k : UJ σ J, mat k - 1 = (1 - e) • (mat g - 1) ∧ mat k⁻¹ - 1 = (1 - e) • (mat g⁻¹ - 1) ∧ χ k = χ g := by
  have hee : (1 - e) * e = 0 := by rw [mul_comm]; exact hker _ (by simp [he])
  have ext : ∀ {X Y : Matrix n n A}, X.map π = Y.map π → (1 - e) • X = (1 - e) • Y → X = Y := by
    intro X Y h1 h2
    ext i j
    have a1 : π (X i j) = π (Y i j) := congrFun (congrFun h1 i) j
    have a2 : (1 - e) * X i j = (1 - e) * Y i j := congrFun (congrFun h2 i) j
    linear_combination a2 + hker (X i j - Y i j) (by rw [map_sub, a1, sub_self])
  have ex : ∀ Y : Matrix n n B, ∃ X : Matrix n n A, X.map π = Y ∧ (1 - e) • X = (1 - e) • 1 := by
    intro Y
    refine ⟨e • Y.map (Function.surjInv hs) + (1 - e) • 1, ?_, ?_⟩
    · ext i j
      simp [he, Function.surjInv_eq]
    · rw [smul_add, smul_smul, smul_smul, hee, zero_smul, zero_add]
      congr 1
      linear_combination -hee
  choose l hl hl' using ex
  have hπ1 : (1 : Matrix n n A).map π = 1 := Matrix.map_one _ (map_zero π) (map_one π)
  have hr : ∀ X Y, (1 - e) • (X * l Y) = (1 - e) • X := fun X Y => by
    rw [← mul_smul_comm, hl', mul_smul_comm, mul_one]
  have hlf : ∀ X Y, (1 - e) • (l Y * X) = (1 - e) • X := fun X Y => by
    rw [← smul_mul_assoc, hl', smul_mul_assoc, one_mul]
  let L : Matrix n n B →* Matrix n n A :=
    { toFun := l
      map_one' := ext (by rw [hl, hπ1]) (hl' _)
      map_mul' := fun X Y => ext (by rw [Matrix.map_mul, hl, hl, hl]) (by rw [hr, hl', hl']) }
  have hσl : ∀ Y, (1 - e) • (l Y).map σ = (1 - e) • 1 := fun Y => by
    have := congrArg (·.map σ) (hl' Y)
    simp only [Matrix.map_smul' _ _ _ (map_mul σ), map_sub, map_one, hσe] at this
    rwa [Matrix.map_one _ (map_zero σ) (map_one σ)] at this
  let ι : UJ σ' (J.map π) →* UJ σ J := ((Units.map L).comp (UJ σ' (J.map π)).subtype).codRestrict _ fun y => by
    show cT σ (l (mat y)) * J * l (mat y) = J
    refine ext ?_ ?_
    · rw [Matrix.map_mul, Matrix.map_mul, cT_map hπ, hl]
      exact y.2
    · rw [hr, ← smul_mul_assoc, cT, ← transpose_smul, hσl, transpose_smul, transpose_one, smul_mul_assoc, one_mul]
  have hι : ∀ y, mat (ι y) = l (mat y) := fun y => rfl
  have h1 : ∀ y, χ (ι y) = 1 := char_eq_one (fun x => by obtain ⟨x, rfl⟩ := hs x; rw [← hπ, ← hπ, hσ])
    (hF.map hπ) hgen (χ.comp ι) fun y y' h => hχ _ _ (ext
      (by rw [Matrix.map_mul, Matrix.map_mul, map_map_comm hπ, hι, hι, hl, hl, h])
      (by rw [hι, hι, hlf, ← mul_smul_comm, hσl, mul_smul_comm, mul_one]))
  let y : UJ σ' (J.map π) := ⟨bc π g, by
    show cT σ' ((mat g).map π) * J.map π * (mat g).map π = J.map π
    rw [← cT_map hπ, ← Matrix.map_mul, ← Matrix.map_mul]
    exact congrArg (·.map π) g.2⟩
  have fin : ∀ X Y : Matrix n n A, X.map π = 1 → (1 - e) • X = (1 - e) • Y → X - 1 = (1 - e) • (Y - 1) := by
    intro X Y h1 h2
    refine ext ?_ ?_
    · rw [Matrix.map_sub _ (map_sub π), h1, hπ1, Matrix.map_smul' _ _ _ (map_mul π)]
      simp [he]
    · rw [smul_smul, smul_sub, h2, ← smul_sub]
      congr 1
      linear_combination hee
  refine ⟨g * ι y⁻¹, fin _ _ ?_ (hr _ _), ?_, by rw [map_mul, h1, mul_one]⟩
  · show (mat g * l (mat y⁻¹)).map π = 1
    rw [Matrix.map_mul, hl]
    exact Units.mul_inv (bc π (g : GL n A))
  · rw [map_inv, _root_.mul_inv_rev, inv_inv]
    refine fin _ _ ?_ (hlf _ _)
    show (l (mat y) * mat g⁻¹).map π = 1
    rw [Matrix.map_mul, hl]
    exact Units.mul_inv (bc π (g : GL n A))
end GlobalTheory.AdelicUnimod
