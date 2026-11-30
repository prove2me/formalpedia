-- Prove2me | solution 1 for PI.AprimeInfW.sumLPres_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:29:15.779277+00:00
-- url     : https://prove2.me/submissions/54109eae-66cb-44f0-ac4f-f42f5d27ebca

import Mathlib
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
import Definitions.hex_8b.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_SumLPresHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
namespace PI.AprimeInfW
theorem _root_.solution : SumLPres := by
  intro n ε m h hmh horth ι η _ _ L₀ L₁

  have mkE : ∀ (κ : Type) [Fintype κ], ∃ e : EuclideanSpace ℝ κ ≃ᵐ (κ → ℝ),
      MeasurePreserving e ∧ ∀ x, e x = WithLp.ofLp x := by
    intro κ _
    refine ⟨{ toEquiv := WithLp.equiv 2 (κ → ℝ)
              measurable_toFun := (PiLp.volume_preserving_ofLp κ).measurable
              measurable_invFun := ?_ }, ?_, fun x => rfl⟩
    · first
      | exact (PiLp.volume_preserving_toLp κ).measurable
      | exact WithLp.measurable_toLp 2 _
      | fun_prop
      | measurability
    · exact PiLp.volume_preserving_ofLp κ
  obtain ⟨eι, heι, heιa⟩ := mkE ι
  obtain ⟨eη, heη, heηa⟩ := mkE η
  obtain ⟨eS, heS, heSa⟩ := mkE (ι ⊕ η)
  have heSs : ∀ f, (eS.symm f).ofLp = f := fun f => by rw [← heSa, eS.apply_symm_apply]
  let φ : (EuclideanSpace ℝ ι × EuclideanSpace ℝ η) ≃ᵐ EuclideanSpace ℝ (ι ⊕ η) :=
    (eι.prodCongr eη).trans ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ η => ℝ)).symm.trans eS.symm)
  have hsum : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ η => ℝ)) := by
    first
    | exact MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ η => (volume : Measure ℝ))
    | exact MeasureTheory.volume_measurePreserving_sumPiEquivProdPi (fun _ : ι ⊕ η => ℝ)
    | exact MeasureTheory.Measure.volume_preserving_sumPiEquivProdPi (fun _ : ι ⊕ η => ℝ)
    | exact MeasureTheory.measurePreserving_sumPiEquivProdPi_of_measurePreserving
  have hφ : MeasurePreserving φ :=
    ((MeasurePreserving.symm _ heS).comp (MeasurePreserving.symm _ hsum)).comp (heι.prod heη)
  have hφl : ∀ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ η, ∀ i, (φ q).ofLp (Sum.inl i) = q.1.ofLp i := by
    intro q i
    show (eS.symm ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ η => ℝ)).symm (eι q.1, eη q.2))).ofLp
      (Sum.inl i) = _
    rw [heSs, heιa]
    first
    | rfl
    | simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  have hφr : ∀ q : EuclideanSpace ℝ ι × EuclideanSpace ℝ η, ∀ j, (φ q).ofLp (Sum.inr j) = q.2.ofLp j := by
    intro q j
    show (eS.symm ((MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ η => ℝ)).symm (eι q.1, eη q.2))).ofLp
      (Sum.inr j) = _
    rw [heSs, heηa]
    first
    | rfl
    | simp [MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi]
  have hφl' : ∀ u : EuclideanSpace ℝ (ι ⊕ η), ∀ i, (φ.symm u).1.ofLp i = u.ofLp (Sum.inl i) := by
    intro u i
    rw [← hφl, φ.apply_symm_apply]
  have hφr' : ∀ u : EuclideanSpace ℝ (ι ⊕ η), ∀ j, (φ.symm u).2.ofLp j = u.ofLp (Sum.inr j) := by
    intro u j
    rw [← hφr, φ.apply_symm_apply]

  have key : ∀ q, ‖(sumL ε m h hmh L₀ L₁ q : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ = ‖φ q‖ := by
    intro q
    have e0 : (sumL ε m h hmh L₀ L₁ q : EuclideanSpace ℝ (Fin n × Fin n × Bool)) =
        (L₀ q.1 : EuclideanSpace ℝ (Fin n × Fin n × Bool)) +
          (L₁ q.2 : EuclideanSpace ℝ (Fin n × Fin n × Bool)) := rfl
    have horth' := horth _ (L₀ q.1).2 _ (L₁ q.2).2
    have e1 := norm_add_sq_eq_norm_sq_add_norm_sq_real horth'
    have n0 : ‖(L₀ q.1 : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ = ‖q.1‖ := L₀.norm_map q.1
    have n1 : ‖(L₁ q.2 : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ = ‖q.2‖ := L₁.norm_map q.2
    have e2 : ‖φ q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_sum_type]
      simp only [hφl, hφr]
    have e3 : ‖(sumL ε m h hmh L₀ L₁ q : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ ^ 2 =
        ‖φ q‖ ^ 2 := by
      rw [e2, e0, sq, e1, n0, n1]
      ring
    rw [← Real.sqrt_sq (norm_nonneg (sumL ε m h hmh L₀ L₁ q : EuclideanSpace ℝ (Fin n × Fin n × Bool))),
      ← Real.sqrt_sq (norm_nonneg (φ q)), e3]

  let sp : EuclideanSpace ℝ (ι ⊕ η) →ₗ[ℝ] EuclideanSpace ℝ ι × EuclideanSpace ℝ η :=
    { toFun := φ.symm
      map_add' := fun u w => by
        ext k
        · simp [hφl']
        · simp [hφr']
      map_smul' := fun c u => by
        ext k
        · simp [hφl']
        · simp [hφr'] }
  let ψi : EuclideanSpace ℝ (ι ⊕ η) →ₗᵢ[ℝ] gLie ε :=
    { (sumL ε m h hmh L₀ L₁).comp sp with
      norm_map' := fun v => by
        show ‖(sumL ε m h hmh L₀ L₁ (φ.symm v) : EuclideanSpace ℝ (Fin n × Fin n × Bool))‖ = ‖v‖
        rw [key, φ.apply_symm_apply] }
  have hsurj : Function.Surjective ψi := by
    intro x
    have hx : (x : EuclideanSpace ℝ (Fin n × Fin n × Bool)) ∈ m ⊔ h := by
      rw [hmh]
      exact x.2
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    refine ⟨φ (L₀.symm ⟨a, ha⟩, L₁.symm ⟨b, hb⟩), ?_⟩
    show sumL ε m h hmh L₀ L₁ (φ.symm (φ (L₀.symm ⟨a, ha⟩, L₁.symm ⟨b, hb⟩))) = x
    rw [φ.symm_apply_apply]
    apply Subtype.ext
    show (L₀ (L₀.symm ⟨a, ha⟩) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) +
      (L₁ (L₁.symm ⟨b, hb⟩) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) = x
    rw [L₀.apply_symm_apply, L₁.apply_symm_apply]
    exact hab
  let ψ : EuclideanSpace ℝ (ι ⊕ η) ≃ₗᵢ[ℝ] gLie ε := LinearIsometryEquiv.ofSurjective ψi hsurj
  have hψ : MeasurePreserving ψ := ψ.measurePreserving
  let T : (EuclideanSpace ℝ ι × EuclideanSpace ℝ η) ≃ᵐ gLie ε :=
    φ.trans ψ.toHomeomorph.toMeasurableEquiv
  have hT : MeasurePreserving T := hψ.comp hφ
  have hFT : ∀ q, sumL ε m h hmh L₀ L₁ q = T q := by
    intro q
    show sumL ε m h hmh L₀ L₁ q = sumL ε m h hmh L₀ L₁ (φ.symm (φ q))
    rw [φ.symm_apply_apply]
  have hFT' : ⇑(sumL ε m h hmh L₀ L₁) = ⇑T := funext hFT
  refine ⟨?_, fun S hS => ⟨?_, fun g _ => ?_⟩⟩
  · rw [hFT']
    exact T.injective
  · rw [hFT']
    exact T.measurableSet_image.mpr hS
  · rw [hFT']
    exact (hT.setLIntegral_comp_emb T.measurableEmbedding g S).symm
end PI.AprimeInfW
