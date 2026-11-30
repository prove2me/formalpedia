-- Prove2me | solution 1 for GlobalTheory.GaugeEx.HermMod.haar_measure_gram_GL2_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:08:35.458907+00:00
-- url     : https://prove2.me/submissions/d6161d6f-4c9b-4150-a6e0-af48bff1537a

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_28.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusTensorEqModulusNorm
import Definitions.hex_26.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarMeasureGramGL2ActionTensor
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_4d.hex_09.Thm_GlobalTheory_GaugeEx_HermMod_Scales_shearL
import Theorems.hex_97.hex_6c.Thm_GlobalTheory_GaugeEx_HermMod_Scales_shearR
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_GaugeEx_HermMod_Scales_mul
import Theorems.hex_2b.hex_75.Thm_GlobalTheory_GaugeEx_HermMod_trace_tensor
import Theorems.hex_cd.hex_d7.Thm_GlobalTheory_GaugeEx_HermMod_sigR_sigR
import Theorems.hex_d0.hex_e7.Thm_GlobalTheory_GaugeEx_HermMod_exists_norm
import Theorems.hex_e5.hex_f4.Thm_GlobalTheory_GaugeEx_HermMod_hR_symm
import Theorems.hex_a5.hex_d6.Thm_GlobalTheory_GaugeEx_HermMod_qR_eq
import Theorems.hex_09.hex_9d.Thm_GlobalTheory_GaugeEx_HermMod_algebraMap_inj
import Theorems.hex_2c.hex_e4.Thm_GlobalTheory_GaugeEx_HermMod_hR_lrAct
import Theorems.hex_78.hex_77.Thm_GlobalTheory_GaugeEx_HermMod_lrAct_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c3.hex_1e.Thm_GlobalTheory_AdelicUnitaryTop_continuous_sigR
import Theorems.hex_b8.hex_6d.Thm_GlobalTheory_GaugeEx_modu_basic
import Theorems.hex_ac.hex_03.Thm_GlobalTheory_GaugeEx_modu_eq_modu_norm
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
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.HermMod
namespace GlobalTheory.GaugeEx.HermMod
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [LocallyCompactSpace R] [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R], ∀ (lam : Measure (R ⊗[F] E)) (ν : Measure R) (γ : GL (Fin 2) E), lam.IsAddHaarMeasure → ν.IsAddHaarMeasure → ∃ Φ : (R × (R ⊗[F] E) × R) ≃ₜ (R × (R ⊗[F] E) × R), (∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ X : (Fin 2 → Fin M → R ⊗[F] E), gram3 R σ J (lrAct 1 ((γ : Matrix (Fin 2) (Fin 2) E).map (inclR R)) X) = Φ (gram3 R σ J X)) ∧ ν.prod (lam.prod ν) = (modu (R ⊗[F] E) (inclR R (γ : Matrix (Fin 2) (Fin 2) E).det) ^ 2) • (ν.prod (lam.prod ν)).map Φ := by
  intro F E _ _ _ _ _ σ h R _ _ _ _ _ _ _ _ _ lam ν γ hlam hν
  have hA : Continuous (algebraMap R (R ⊗[F] E)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap R (R ⊗[F] E))
  have hT : Continuous (Algebra.trace R (R ⊗[F] E)) :=
    IsModuleTopology.continuous_of_linearMap _
  have hun : ∀ e : E, e ≠ 0 → IsUnit (inclR (F := F) R e) := fun e he => (Ne.isUnit he).map _
  obtain ⟨-, hmul, hone, -⟩ := modu_basic (R ⊗[F] E)
  suffices H : ∀ g : Matrix (Fin 2) (Fin 2) E, g.det ≠ 0 →
      ∃ f : (R × (R ⊗[F] E) × R) → (R × (R ⊗[F] E) × R),
        (∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
          ∀ X : (Fin 2 → Fin M → R ⊗[F] E),
            gram3 R σ J (lrAct 1 (g.map (inclR R)) X) = f (gram3 R σ J X)) ∧
        Scales (ν.prod (lam.prod ν)) f (modu (R ⊗[F] E) (inclR R g.det) ^ 2) by
    obtain ⟨f, h1, Φ, rfl, h2⟩ := H γ γ.det_ne_zero
    exact ⟨Φ, h1, h2⟩
  intro g hg
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero (fun g : Matrix (Fin 2) (Fin 2) E =>
      ∃ f : (R × (R ⊗[F] E) × R) → (R × (R ⊗[F] E) × R),
        (∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
          ∀ X : (Fin 2 → Fin M → R ⊗[F] E),
            gram3 R σ J (lrAct 1 (g.map (inclR R)) X) = f (gram3 R σ J X)) ∧
        Scales (ν.prod (lam.prod ν)) f (modu (R ⊗[F] E) (inclR R g.det) ^ 2)) g hg ?_ ?_ ?_
  · intro D hD
    rw [Matrix.det_diagonal, Fin.prod_univ_two] at hD ⊢
    have u0 := hun _ (left_ne_zero_of_mul hD)
    have u1 := hun _ (right_ne_zero_of_mul hD)
    obtain ⟨n0, hn0⟩ := exists_norm R h (inclR R (D 0))
    obtain ⟨n1, hn1⟩ := exists_norm R h (inclR R (D 1))
    obtain ⟨v0, e0⟩ := modu_eq_modu_norm F E σ h R _ _ u0 hn0
    obtain ⟨v1, e1⟩ := modu_eq_modu_norm F E σ h R _ _ u1 hn1
    obtain ⟨-, e2⟩ := modu_eq_modu_norm F E σ h R _ n0 (u0.map (sigR R σ))
      (by rw [hn0, sigR_sigR R h, mul_comm])
    refine ⟨_, ?_, by
      have := (Scales.mul ν hν v0).prod ((Scales.mul lam hlam ((u0.map (sigR R σ)).mul u1)).prod
        (Scales.mul ν hν v1))
      rw [hmul _ _ (u0.map (sigR R σ)) u1, e2, e1] at this
      rw [map_mul, hmul _ _ u0 u1, e0, e1]
      convert this using 1
      ring⟩
    intro M J hJ X
    refine Prod.ext (algebraMap_inj (F := F) (E := E) R ?_) (Prod.ext ?_ (algebraMap_inj (F := F) (E := E) R ?_))
    all_goals simp [-Algebra.TensorProduct.algebraMap_apply, gram3, qR_eq R h hJ, hR_lrAct, hn0, hn1]
    all_goals ring
  · rintro ⟨i, j, hij, t⟩
    obtain ⟨n, hn⟩ := exists_norm R h (inclR R t)
    rw [Matrix.TransvectionStruct.det, map_one, hone, one_pow]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · refine ⟨_, ?_, by
        have := ((Scales.id ν).prod (Scales.shearL lam ν
          (g := fun c => Algebra.trace R (R ⊗[F] E) (sigR R σ (inclR R t) * c)) (by fun_prop))).comp
          (Scales.shearL ν (lam.prod ν)
            (g := fun a => (inclR R t * algebraMap R (R ⊗[F] E) a, n * a)) (by fun_prop))
        simpa only [mul_one] using this⟩
      intro M J hJ X
      refine Prod.ext (algebraMap_inj (F := F) (E := E) R ?_) (Prod.ext ?_ (algebraMap_inj (F := F) (E := E) R ?_))
      all_goals simp [-Algebra.TensorProduct.algebraMap_apply, gram3, qR_eq R h hJ, hR_lrAct, hn, trace_tensor R h, sigR_sigR R h, hR_symm R h hJ,
        Matrix.TransvectionStruct.toMatrix, Matrix.transvection]
      all_goals ring
    · refine ⟨_, ?_, by
        have := (Scales.shearR ν (lam.prod ν)
            (g := fun p => Algebra.trace R (R ⊗[F] E) (sigR R σ (inclR R t) * sigR R σ p.1) + n * p.2)
            (by have := GlobalTheory.AdelicUnitaryTop.continuous_sigR R σ; fun_prop)).comp
          ((Scales.id ν).prod (Scales.shearR lam ν
          (g := fun d => sigR R σ (inclR R t) * algebraMap R (R ⊗[F] E) d) (by fun_prop)))
        simpa only [mul_one] using this⟩
      intro M J hJ X
      refine Prod.ext (algebraMap_inj (F := F) (E := E) R ?_) (Prod.ext ?_ (algebraMap_inj (F := F) (E := E) R ?_))
      all_goals simp [-Algebra.TensorProduct.algebraMap_apply, gram3, qR_eq R h hJ, hR_lrAct, hn, trace_tensor R h, sigR_sigR R h, hR_symm R h hJ,
        Matrix.TransvectionStruct.toMatrix, Matrix.transvection]
      all_goals ring
    · exact absurd rfl hij
  · rintro A B hA hB ⟨f, hf, sf⟩ ⟨k, hk, sk⟩
    refine ⟨k ∘ f, fun M J hJ X => ?_, ?_⟩
    · rw [Matrix.map_mul, lrAct_mul, hk M J hJ, hf M J hJ]; rfl
    · rw [Matrix.det_mul, map_mul, hmul _ _ (hun _ hA) (hun _ hB), mul_pow]
      exact sf.comp sk
end GlobalTheory.GaugeEx.HermMod
