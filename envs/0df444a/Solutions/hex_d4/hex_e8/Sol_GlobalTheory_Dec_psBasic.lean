-- Prove2me | solution 1 for GlobalTheory.Dec.psBasic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:49:35.194568+00:00
-- url     : https://prove2.me/submissions/3a8a776c-6799-4b7f-ab64-f3beae3d85d9

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_5f.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOne
import Theorems.hex_c9.hex_19.Thm_GlobalTheory_Dec_posDef_mem_kConjNonzeroMinorsSet
import Theorems.hex_1c.hex_66.Thm_GlobalTheory_Dec_continuous_leadMinor_conj
import Theorems.hex_82.hex_fb.Thm_GlobalTheory_Dec_isOpen_kConjNonzeroMinorsSet
import Theorems.hex_14.hex_ab.Thm_GlobalTheory_Dec_differentiable_leadMinor_mul
import Theorems.hex_61.hex_0c.Thm_GlobalTheory_Dec_IsTau_isURepOn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG
import Theorems.hex_8b.hex_e3.Thm_GlobalTheory_Dec_FormF_avgSchur
import Theorems.hex_c0.hex_73.Thm_GlobalTheory_Dec_FormF_toMK_cont
import Theorems.hex_42.hex_f3.Thm_GlobalTheory_Dec_Phi_at_one
import Theorems.hex_ea.hex_03.Thm_GlobalTheory_differentiableOn_integral_of_holomorphic_of_continuousOn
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.Dec.FormF
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec
variable {n : ℕ}
namespace GlobalTheory.Dec
theorem _root_.solution : PsBasic := by
  intro n ε lam W _ _ τ w _hlam htau
  have hrep : IsURepOn (Formalism.REAL.Kset ε) τ := htau.isURepOn
  obtain ⟨hfd, -, -, -, hirr, hw, -⟩ := htau
  haveI := hfd
  haveI : CompleteSpace W := FiniteDimensional.complete ℂ W
  have hK : ∀ k : KG ε, toMK k ∈ Formalism.REAL.Kset ε := fun k => (mem_KG ε _).1 k.2
  have hinv : ∀ k : KG ε, (toMK k)⁻¹ = star (toMK k) := fun k =>
    Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp (hK k).1)
  have hτc : Continuous (fun k : KG ε => τ (toMK k) w) :=
    (hrep.2.2 w).comp_continuous (toMK_cont ε) hK
  have hPc : Continuous (fun k : KG ε => (innerSL ℂ (τ (toMK k) w)).smulRight (τ (toMK k) w)) := by
    have := (ContinuousLinearMap.smulRightL ℂ W W).continuous₂.comp₂ ((innerSL ℂ).continuous.comp hτc) hτc
    exact this
  refine ⟨isOpen_kConjNonzeroMinorsSet ε, fun x hx => posDef_mem_kConjNonzeroMinorsSet ε hx, ?_, ?_⟩
  · have hU := isOpen_kConjNonzeroMinorsSet ε
    have hmem : ∀ k : KG ε, ∀ z ∈ {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε}, ∀ i : Fin n,
        leadMinor ((toMK k)⁻¹ * Matrix.of z * toMK k) (i.val + 1) i.isLt ≠ 0 :=
      fun k z hz i => hz (toMK k) (hK k) i
    have hcont : ContinuousOn (Function.uncurry fun (k : KG ε) (z : Fin n → Fin n → ℂ) =>
        Phi lam ((toMK k)⁻¹ * Matrix.of z * toMK k) •
          (innerSL ℂ (τ (toMK k) w)).smulRight (τ (toMK k) w))
        (Set.univ ×ˢ {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε}) := by
      show ContinuousOn (fun q : KG ε × (Fin n → Fin n → ℂ) =>
        Phi lam ((toMK q.1)⁻¹ * Matrix.of q.2 * toMK q.1) •
          (innerSL ℂ (τ (toMK q.1) w)).smulRight (τ (toMK q.1) w)) _
      have hA : ContinuousOn (fun q : KG ε × (Fin n → Fin n → ℂ) =>
          Phi lam ((toMK q.1)⁻¹ * Matrix.of q.2 * toMK q.1))
          (Set.univ ×ˢ {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε}) := by
        unfold Phi
        exact continuousOn_finset_prod _ fun i _ =>
          (continuous_leadMinor_conj ε (i.val + 1) i.isLt).continuousOn.zpow₀ _
            fun q hq => Or.inl (hmem q.1 q.2 hq.2 i)
      have hB : ContinuousOn (fun q : KG ε × (Fin n → Fin n → ℂ) =>
          (innerSL ℂ (τ (toMK q.1) w)).smulRight (τ (toMK q.1) w))
          (Set.univ ×ˢ {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε}) :=
        (hPc.comp continuous_fst).continuousOn
      exact hA.smul hB
    have hdiff : ∀ k : KG ε, DifferentiableOn ℂ (fun z : Fin n → Fin n → ℂ =>
        Phi lam ((toMK k)⁻¹ * Matrix.of z * toMK k) •
          (innerSL ℂ (τ (toMK k) w)).smulRight (τ (toMK k) w))
        {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε} := by
      intro k
      apply DifferentiableOn.smul_const
      unfold Phi
      have hg : ∀ i : Fin n, DifferentiableOn ℂ (fun z : Fin n → Fin n → ℂ =>
          leadMinor ((toMK k)⁻¹ * Matrix.of z * toMK k) (i.val + 1) i.isLt ^ (-(sInt lam i)))
          {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε} := fun i =>
        ((differentiable_leadMinor_mul _ _ (i.val + 1) i.isLt).differentiableOn).zpow
          (Or.inl fun z hz => hmem k z hz i)
      have hprod : ∀ s : Finset (Fin n), DifferentiableOn ℂ (fun z : Fin n → Fin n → ℂ =>
          ∏ i ∈ s, leadMinor ((toMK k)⁻¹ * Matrix.of z * toMK k) (i.val + 1) i.isLt ^ (-(sInt lam i)))
          {z : Fin n → Fin n → ℂ | Matrix.of z ∈ U1 ε} := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · simp only [Finset.prod_empty]
          exact differentiableOn_const _
        · intro a s ha ih
          simp only [Finset.prod_insert ha]
          exact (hg a).mul ih
      exact hprod Finset.univ
    have hint := (GlobalTheory.differentiableOn_integral_of_holomorphic_of_continuousOn (μ := muK ε) hU hcont hdiff).1
    unfold ps
    exact DifferentiableOn.congr (hint.const_smul (Module.finrank ℂ W : ℂ)) fun z _ => rfl
  · have hI : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : KG ε → E), Continuous f →
        Integrable f (muK ε) := fun f hf =>
      integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)
    have h1 : ∀ k : KG ε, Phi lam ((toMK k)⁻¹ * 1 * toMK k) = 1 := fun k => by
      rw [hinv, Matrix.mul_one, Matrix.mem_unitaryGroup_iff'.mp (hK k).1, Phi_at_one]
    unfold ps
    simp_rw [h1, one_smul]
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    obtain ⟨c, -, hc⟩ := avgSchur n ε W τ w hfd hrep hirr hw0
    have hnorm : ∀ k : KG ε, ‖τ (toMK k) w‖ = 1 := fun k => by rw [hrep.2.1 _ (hK k), hw]
    let b := stdOrthonormalBasis ℂ W
    have hsum : (Module.finrank ℂ W : ℂ) * c = 1 := by
      have e1 : ∀ i, ∫ k : KG ε, ⟪τ (toMK k) w, b i⟫_ℂ * ⟪b i, τ (toMK k) w⟫_ℂ ∂(muK ε) = c := by
        intro i
        have hbi : ⟪b i, b i⟫_ℂ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
        have := hc (b i) (innerSL ℂ (b i))
        simp only [show ∀ a b : W, (innerSL ℂ a) b = ⟪a, b⟫_ℂ from fun _ _ => rfl, hbi, mul_one] at this
        exact this
      have e2 : ∑ i, ∫ k : KG ε, ⟪τ (toMK k) w, b i⟫_ℂ * ⟪b i, τ (toMK k) w⟫_ℂ ∂(muK ε) = 1 := by
        rw [← integral_finset_sum _ fun i _ => hI (fun k : KG ε => ⟪τ (toMK k) w, b i⟫_ℂ * ⟪b i, τ (toMK k) w⟫_ℂ)
          ((hτc.inner continuous_const).mul (continuous_const.inner hτc))]
        simp_rw [b.sum_inner_mul_inner]
        have hone : ∀ k : KG ε, ⟪τ (toMK k) w, τ (toMK k) w⟫_ℂ = 1 := fun k => by
          rw [inner_self_eq_norm_sq_to_K, hnorm]; simp
        simp_rw [hone]
        simp
      simp_rw [e1] at e2
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using e2
    ext u
    rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.integral_apply (hI _ hPc),
      ContinuousLinearMap.id_apply]
    simp only [ContinuousLinearMap.smulRight_apply, show ∀ a b : W, (innerSL ℂ a) b = ⟪a, b⟫_ℂ from fun _ _ => rfl]
    apply ext_inner_left ℂ
    intro y
    rw [inner_smul_right, ← integral_inner (hI (fun k : KG ε => ⟪τ (toMK k) w, u⟫_ℂ • τ (toMK k) w)
      ((hτc.inner continuous_const).smul hτc))]
    simp_rw [inner_smul_right]
    have := hc u (innerSL ℂ y)
    simp only [show ∀ a b : W, (innerSL ℂ a) b = ⟪a, b⟫_ℂ from fun _ _ => rfl] at this
    rw [this, ← mul_assoc, hsum, one_mul]
end GlobalTheory.Dec
