-- Prove2me | solution 1 for GlobalTheory.Mem.ClassFinite.exists_int_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:00:13.912853+00:00
-- url     : https://prove2.me/submissions/29f15740-28b7-4fe2-8deb-ca0e37b77d7a

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_74.hex_48.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsFiniteUnitaryClassesOfDualEqSmul_87ddafdad67ddc06
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Theorems.hex_f1.hex_47.Thm_GlobalTheory_Mem_ClassFinite_single_mem_intLat
import Theorems.hex_73.hex_41.Thm_GlobalTheory_Mem_ClassFinite_one_tmul_mem_iff
import Theorems.hex_a2.hex_75.Thm_GlobalTheory_Mem_ClassFinite_mul_mem_int
import Theorems.hex_9f.hex_ee.Thm_GlobalTheory_Mem_ClassFinite_mem_hat_intLat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_ba.hex_a3.Thm_GlobalTheory_AdLat_galoisAut_mem_adelicCompletionOfElementSet
import Theorems.hex_29.hex_4c.Thm_GlobalTheory_HermClass_exists_int_mul_isIntegral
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
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory.AdLat
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ClassFinite
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.ClassFinite
theorem _root_.solution (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (hG : G.det ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧
      (∀ z ∈ hat F (intLat E n : Set (Fin n → E)), ∀ w ∈ hat F (intLat E n : Set (Fin n → E)),
        ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (N : E)) * hermA c G z w ∈ hat1 F (intSet E)) ∧
      ∀ z : Fin n → RA F E, (∀ w ∈ hat F (intLat E n : Set (Fin n → E)), hermA c G z w ∈ hat1 F (intSet E)) →
        ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (N : E) : RA F E) • z ∈ hat F (intLat E n : Set (Fin n → E)) := by
  obtain ⟨N, hN, hNi⟩ := HermClass.exists_int_mul_isIntegral E
    ((Set.finite_range fun p : Fin n × Fin n => G p.1 p.2).union
      (Set.finite_range fun p : Fin n × Fin n => G⁻¹ p.1 p.2))
  refine ⟨N, hN, fun z hz w hw => ?_, fun z hz => ?_⟩
  · rw [mem_hat_intLat] at hz hw
    simp only [hermA, Finset.mul_sum]
    refine sum_mem fun a _ => sum_mem fun b _ => ?_
    have h1 := mul_mem_int (mul_mem_int (hz a) ((one_tmul_mem_iff (F := F) _).2 (hNi _ (Or.inl ⟨(a, b), rfl⟩))))
      (galoisAut_mem_adelicCompletionOfElementSet F c (I := intSet E) (J := intSet E)
        (fun x hx => IsIntegral.map (c : E →+* E).toIntAlgHom hx) (hw b))
    have e : (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] ((N : E) * G a b) =
        ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (N : E)) * ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] G a b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e] at h1
    convert h1 using 1
    ring
  · have h1 : ∀ b, (z ᵥ* G.map (inclR (F := F) (FiniteAdeleRing (𝓞 F) F))) b ∈ hat1 F (intSet E) := fun b => by
      have := hz _ (Translate.fv_mem_hat (F := F) (single_mem_intLat b isIntegral_one))
      convert this using 1
      simp only [hermA, Matrix.vecMul, dotProduct, Matrix.map_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · simp [fv, inclR, ← Algebra.TensorProduct.one_def]
      · intro b' _ hb; simp [fv, hb]
      · simp
    have h2 : (z ᵥ* G.map (inclR (F := F) (FiniteAdeleRing (𝓞 F) F))) ᵥ*
        G⁻¹.map (inclR (F := F) (FiniteAdeleRing (𝓞 F) F)) = z := by
      rw [Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ (Ne.isUnit hG),
        Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
    rw [← h2, mem_hat_intLat]
    intro i
    generalize z ᵥ* G.map (inclR (F := F) (FiniteAdeleRing (𝓞 F) F)) = u at h1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Matrix.map_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    have h3 := mul_mem_int (h1 b) ((one_tmul_mem_iff (F := F) _).2 (hNi _ (Or.inr ⟨(b, i), rfl⟩)))
    have e : (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] ((N : E) * G⁻¹ b i) =
        ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (N : E)) * inclR (F := F) (FiniteAdeleRing (𝓞 F) F) (G⁻¹ b i) := by
      simp [inclR]
    rw [e] at h3
    convert h3 using 1
    ring
end GlobalTheory.Mem.ClassFinite
