-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.evalP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:07:04.921284+00:00
-- url     : https://prove2.me/submissions/827d3a24-399e-4b14-85d4-28d0d8a9de4c

import Definitions.hex_4f.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPB
import Definitions.hex_3f.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CapIdx
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_92.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_StandardBasisEmbedding_key
import Theorems.hex_72.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorMembership_cminor_mem
import Theorems.hex_d8.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_beta_formula
import Theorems.hex_6d.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cminor_cast
import Theorems.hex_ff.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cminor_reindex
import Theorems.hex_3e.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cminor_resE
import Theorems.hex_2b.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cont_of_smoothOnG
import Theorems.hex_85.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_frameGl
import Theorems.hex_1d.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_gen_stable
import Theorems.hex_59.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_gen_stable_frame
import Theorems.hex_e4.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_isGlRep_reindex
import Theorems.hex_c0.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_isGlRep_resE
import Theorems.hex_bb.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_le_gen
import Theorems.hex_64.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_per_sum
import Theorems.hex_3e.hex_e5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_per_tMap_single
import Theorems.hex_2a.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_sum_beta_nnPlus
import Theorems.hex_ff.hex_6b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_tMap_sum
import Theorems.hex_76.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliB
import Theorems.hex_c6.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_whittakerZeroStatement
import Theorems.hex_9f.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_int_of_bound
import Theorems.hex_08.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_per_gap
import Theorems.hex_c6.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_cast
import Theorems.hex_67.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_reindex
import Theorems.hex_37.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvaluationEquivalence_per_lin
import Theorems.hex_66.hex_bc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_decDeriv
import Theorems.hex_98.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_mul
import Theorems.hex_f8.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_MidM_mul
import Theorems.hex_af.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_uh_det
import Theorems.hex_49.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_frameLaw
import Theorems.hex_c4.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_gapNeed
import Theorems.hex_64.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tMap_spec
import Theorems.hex_74.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmC_good_genSub
import Theorems.hex_14.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmD_cJL_coe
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open CapelliMinorRestriction
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : EvalPStatement := by
  intro k r ε u lam h H _ _ _ σ D E V T μ ι hσ hD hV hcas hK hμ hψ hp hq hgap hHC hGap z c Vp _ _ _ π μW μN P hP hB x₀ w v ξ s g hx₀ hg hu hne
  have hE : IsGlRep E := hD.1
  have hB2 := hB
  unfold IsBData at hB2
  obtain ⟨-, hTz, -, -, hW, hN⟩ := hB2
  have hP2 := hP
  unfold Formalism.MainNotions.S.IsCayley at hP2
  obtain ⟨hPunit, hPJ⟩ := hP2
  have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPunit
  have hGN := gapNeed k r ε h hp hq hgap
  have hdec := S0.DecDeriv.decDeriv _ ε lam h T μ hHC hGap hGN.2 hGN.1 hμ
  set a := aExp ε h with ha_def
  have hb : S0.bS k r < a - 1 := CurveContinuity.per_gap hgap
  have hh : 0 ≤ h := by
    have h1 := hgap
    unfold StepGap at h1
    have h2 : (0 : ℝ) < h - 2 := lt_of_le_of_lt (by positivity) (lt_of_le_of_lt (le_max_left _ _) h1.1)
    linarith
  have ha0 : 0 ≤ a := by
    rw [ha_def]; unfold aExp; positivity
  set S := genSub E V with hS
  have hgood : ∀ f : D, f ∈ S → TmGood ε σ x₀ ((w : D) : H) a ((f : D) : H) :=
    fun f hf => tmC_good_genSub hσ hD hμ hψ ha0 hdec hx₀ w hf
  set ψg := Formalism.MainNotions.S.psiGen k r z c with hψg
  obtain ⟨L, hLdef⟩ : ∃ L : H → Vp, L = fun m => per P μW μN ψg π (coefX σ x₀ ((w : D) : H) m) ξ g :=
    ⟨_, rfl⟩
  have hlin : ∀ m m' : D, m ∈ S → m' ∈ S → ∀ t : ℂ,
      L ((m : H) + t • (m' : H)) = L m + t • L m' := by
    intro m m' hm hm' t
    rw [hLdef]
    exact EvaluationEquivalence.per_lin hP hB hg hb ξ (hgood m hm) (hgood m' hm') t
  have hL0 : L 0 = 0 := by
    have h1 := hlin 0 0 S.zero_mem S.zero_mem 1
    simp only [ZeroMemClass.coe_zero, smul_zero, add_zero, one_smul] at h1
    simpa using h1
  let l : S →ₗ[ℂ] Vp :=
    { toFun := fun m => L ((m : D) : H)
      map_add' := fun m m' => by
        have h1 := hlin m m' m.2 m'.2 1
        simpa using h1
      map_smul' := fun t m => by
        have h1 := hlin 0 m S.zero_mem m.2 t
        simpa [hL0] using h1 }
  have hl : ∀ m : S, l m = L ((m : D) : H) := fun m => rfl

  obtain ⟨g₀, Dk, ψ', hfr, hup, hzero, hkap, hWW, hCD⟩ :=
    frameLaw k r ε u lam h H σ D E V T μ ι hσ hD hV hcas hK hμ hψ hp hq hgap hHC hGap z c Vp π μW μN P hP hB
      x₀ w ξ g hx₀ hg
  have hfr2 := hfr
  unfold Formalism.MainNotions.S.IsFrameW at hfr2
  have hg₀u : IsUnit g₀.det := TransportGeo.uh_det hfr2.1
  have hgu : IsUnit g.det := TransportGeo.uh_det hg
  set Q : Mat k r := g₀⁻¹ * g * P⁻¹ with hQdef
  have hQu : IsUnit Q.det := by
    rw [hQdef, Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_nonsing_inv_det _ hg₀u).mul hgu).mul (Matrix.isUnit_nonsing_inv_det _ hPu)
  have hQQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQu
  have hQQ' : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQu
  have hgQ : g * P⁻¹ = g₀ * Q := by
    rw [hQdef, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv g₀ hg₀u, Matrix.one_mul]
  obtain ⟨c₀, hc₀, hcJ⟩ := CapelliMinorRestriction.beta_formula ε P hPJ z hTz g g₀ Q hfr hgQ
  have hSE : ∀ a' b', ∀ x ∈ S, E a' b' x ∈ S := fun a' b' x hx => CapelliMinorRestriction.gen_stable E V a' b' hx
  have hSF : ∀ a' b', ∀ x ∈ S, frameE Q E a' b' x ∈ S :=
    fun a' b' x hx => CapelliMinorRestriction.gen_stable_frame E V Q a' b' hx
  have hvS : (v : D) ∈ S := CapelliMinorRestriction.le_gen E V v.2
  have hcontT : ∀ (x1 : Fin (2 * r + k + 1) → ℂ) (f : Fin (2 * r + k + 1) → D), (∀ c', f c' ∈ S) →
      ContinuousOn (tMap ε σ x1 x₀ ((w : D) : H) (fun c' => ((f c' : D) : H))) (UJset ε) := by
    intro x1 f hf
    unfold tMap
    apply continuousOn_finset_sum
    intro c' _
    apply ContinuousOn.mul
    · rw [← tmD_cJL_coe]
      exact (tmD_cJL ε x1 (Pi.single c' 1)).continuous.continuousOn
    · exact CapelliMinorRestriction.cont_of_smoothOnG (hgood _ (hf c')).1
  have hintT : ∀ f : Fin (2 * r + k + 1) → D, (∀ c', f c' ∈ S) →
      Integrable (CapelliMinorRestriction.perI P ψg π (tMap ε σ (xJ P z) x₀ ((w : D) : H) (fun c' => ((f c' : D) : H))) ξ g)
        (μW.prod μN) := by
    intro f hf
    obtain ⟨C, hC⟩ := (tMap_spec k r ε lam h H σ D E V T μ ι hσ hD hV hcas hK hμ hψ hp hq hgap hHC hGap
      (xJ P z) x₀ w hx₀ f hf).2.2 []
    exact CurveContinuity.int_of_bound hP hB hg ξ a hb _ (hcontT _ f hf) C hC

  set om : ℂ := ((-(LemK.thV lam s) : ℝ) : ℂ) with hom
  have hcmS : ∀ (p : ℕ) (R C : Fin p → Fin (2 * r + k + 1)) (t : ℂ),
      Capelli.cminor (frameE Q E) R C t (v : D) ∈ S :=
    fun p R C t => CapelliMinorMembership.cminor_mem hSF R C t _ hvS
  have key : ∀ j₀ : Fin (2 * r + k + 1),
      per P μW μN ψg π (tMap ε σ (xJ P z) x₀ ((w : D) : H)
        (fun c' => ((Capelli.nnPlus E (Q⁻¹ *ᵥ Pi.single j₀ 1) om (v : D) c' : D) : H))) ξ g =
      (c₀ * (-1 : ℂ) ^ (2 * r + k + (j₀ : ℕ))) •
        L ((Capelli.cminor (frameE Q E) (Fin.last (2 * r + k)).succAbove j₀.succAbove (om - 1) (v : D) : D) : H) := by
    intro j₀
    set y := Q⁻¹ *ᵥ Pi.single j₀ 1 with hy
    have hnnS : ∀ d, Capelli.nnPlus E y om (v : D) d ∈ S := by
      intro d
      unfold Capelli.nnPlus
      apply Submodule.sum_mem
      intro c' _
      exact S.smul_mem _ (CapelliMinorMembership.cminor_mem hSE _ _ _ _ hvS)
    set F : Fin (2 * r + k + 1) → Mat k r → ℂ := fun d =>
      tMap ε σ (xJ P z) x₀ ((w : D) : H) (Pi.single d ((Capelli.nnPlus E y om (v : D) d : D) : H)) with hF
    have hsing : ∀ d, Pi.single d ((Capelli.nnPlus E y om (v : D) d : D) : H) =
        fun c' => (((Pi.single d (Capelli.nnPlus E y om (v : D) d) : Fin (2 * r + k + 1) → D) c' : D) : H) := by
      intro d
      funext c'
      by_cases hc : c' = d
      · subst hc; simp
      · simp [Pi.single_eq_of_ne hc]
    have hint : ∀ d ∈ (Finset.univ : Finset (Fin (2 * r + k + 1))),
        Integrable (CapelliMinorRestriction.perI P ψg π (F d) ξ g) (μW.prod μN) := by
      intro d _
      simp only [hF]
      rw [hsing d]
      apply hintT
      intro c'
      by_cases hc : c' = d
      · subst hc; simpa using hnnS c'
      · simp [Pi.single_eq_of_ne hc]
    have hfs : tMap ε σ (xJ P z) x₀ ((w : D) : H)
        (fun c' => ((Capelli.nnPlus E y om (v : D) c' : D) : H)) = fun G => ∑ d ∈ Finset.univ, F d G :=
      funext fun G => CapelliMinorRestriction.tMap_sum ε σ (xJ P z) x₀ ((w : D) : H) _ G
    rw [hfs, CapelliMinorRestriction.per_sum P μW μN ψg π Finset.univ F ξ g hint]
    rw [Finset.sum_congr rfl (fun d _ => CapelliMinorRestriction.per_tMap_single ε σ z P hPJ μW μN hW hN ψg π x₀ ((w : D) : H) d
      ((Capelli.nnPlus E y om (v : D) d : D) : H) ξ g)]
    simp only [hcJ]
    have hsumS : (∑ d, (c₀ * Q (Fin.last (2 * r + k)) d) • (⟨Capelli.nnPlus E y om (v : D) d, hnnS d⟩ : S)) =
        (c₀ * (-1 : ℂ) ^ (2 * r + k + (j₀ : ℕ))) •
          (⟨Capelli.cminor (frameE Q E) (Fin.last (2 * r + k)).succAbove j₀.succAbove (om - 1) (v : D),
            hcmS _ _ _ _⟩ : S) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul]
      exact CapelliMinorRestriction.sum_beta_nnPlus (2 * r + k) E hE Q hQQ c₀ j₀ om (v : D)
    have h1 : ∀ d, per P μW μN ψg π (coefX σ x₀ ((w : D) : H) ((Capelli.nnPlus E y om (v : D) d : D) : H)) ξ g =
        l ⟨Capelli.nnPlus E y om (v : D) d, hnnS d⟩ := by
      intro d; rw [hl, hLdef]
    simp only [h1]
    calc ∑ d, (c₀ * Q (Fin.last (2 * r + k)) d) • l ⟨Capelli.nnPlus E y om (v : D) d, hnnS d⟩
        = l (∑ d, (c₀ * Q (Fin.last (2 * r + k)) d) • (⟨Capelli.nnPlus E y om (v : D) d, hnnS d⟩ : S)) := by
          rw [map_sum]; simp only [map_smul]
      _ = _ := by rw [hsumS, map_smul]; rfl

  have hfac : ∀ j, (om - 1 - (r : ℂ) + ((u j : ℝ) : ℂ) - ((k : ℂ) - 1) / 2) ≠ 0 := by
    intro j
    have e : om - 1 - (r : ℂ) + ((u j : ℝ) : ℂ) - ((k : ℂ) - 1) / 2 = ((u j - (lam s + 1 / 2) : ℝ) : ℂ) := by
      rw [hom]; unfold LemK.thV; push_cast; ring
    rw [e, Complex.ofReal_ne_zero, sub_ne_zero]; exact hu j
  have hprod : (∏ j : Fin k, (om - 1 - (r : ℂ) + ((u j : ℝ) : ℂ) - ((k : ℂ) - 1) / 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => hfac j
  have hlv : l ⟨(v : D), hvS⟩ ≠ 0 := by
    rw [hl, hLdef]; exact hne
  have hFE : IsGlRep (frameE Q E) := CapelliMinorRestriction.frameGl Q E hQQ' hQQ hE
  have hRE : IsGlRep (CapelliMinorRestriction.resE (frameE Q E) S hSF) := CapelliMinorRestriction.isGlRep_resE (frameE Q E) S hSF hFE
  have hres : ∀ (R C : Fin (2 * r + k) → Fin (2 * r + k + 1)) (x : ℂ),
      l (Capelli.cminor (CapelliMinorRestriction.resE (frameE Q E) S hSF) R C x ⟨(v : D), hvS⟩) =
        L ((Capelli.cminor (frameE Q E) R C x (v : D) : D) : H) := by
    intro R C x
    rw [hl, CapelliMinorRestriction.cminor_resE]
  have hnz : ∃ j₀ : Fin (2 * r + k + 1),
      L ((Capelli.cminor (frameE Q E) (Fin.last (2 * r + k)).succAbove j₀.succAbove (om - 1) (v : D) : D) : H) ≠ 0 := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · refine ⟨Fin.last (2 * r + k), ?_⟩
      have hkn : k = 2 * r + k := by omega
      obtain ⟨e, he_def⟩ : ∃ e : Fin (k + 1) → Fin (2 * r + k + 1), e = Fin.cast (by omega) := ⟨_, rfl⟩
      have he : Function.Injective e := fun a' b' hab => by
        rw [he_def] at hab; exact Fin.cast_injective _ hab
      have hWW' : ∀ i j, l ∘ₗ (fun a' b' => CapelliMinorRestriction.resE (frameE Q E) S hSF (e a') (e b'))
          (Fin.castSucc i) (Fin.castSucc j) = Dk i j ∘ₗ l := by
        intro i j
        apply LinearMap.ext
        intro m
        have hi : e (Fin.castSucc i) = capIdx k r (Capelli.wIdx k r i) :=
          Fin.ext (by simp [he_def, capIdx, Capelli.wIdx, hr])
        have hj : e (Fin.castSucc j) = capIdx k r (Capelli.wIdx k r j) :=
          Fin.ext (by simp [he_def, capIdx, Capelli.wIdx, hr])
        show L (((CapelliMinorRestriction.resE (frameE Q E) S hSF (e (Fin.castSucc i)) (e (Fin.castSucc j)) m : S) : D) : H) =
          Dk i j (L ((m : D) : H))
        rw [hi, hj, hLdef]
        exact hWW i j m m.2
      have hB0 := Capelli.whittakerZeroStatement S Vp k (fun a' b' => CapelliMinorRestriction.resE (frameE Q E) S hSF (e a') (e b')) Dk l
        (om - 1) hWW'
      have hcm : Capelli.cminor (fun a' b' => CapelliMinorRestriction.resE (frameE Q E) S hSF (e a') (e b'))
          Fin.castSucc Fin.castSucc (om - 1) =
          Capelli.cminor (CapelliMinorRestriction.resE (frameE Q E) S hSF) ((Fin.last (2 * r + k)).succAbove ∘ Fin.cast hkn)
            ((Fin.last (2 * r + k)).succAbove ∘ Fin.cast hkn) (om - 1) := by
        rw [CapelliMinorRestriction.cminor_reindex _ e he]
        congr 1 <;> funext i <;> exact Fin.ext (by simp [he_def, Fin.succAbove_last])
      rw [CapelliMinorRestriction.cminor_cast _ hkn] at hcm
      have h1 := LinearMap.congr_fun hB0 ⟨(v : D), hvS⟩
      simp only [LinearMap.comp_apply] at h1
      rw [hcm, hCD, hres] at h1
      rw [h1]
      have hprod0 : (∏ j : Fin k, (om - 1 + ((u j : ℝ) : ℂ) - ((k : ℂ) - 1) / 2)) ≠ 0 := by
        simpa [hr] using hprod
      exact smul_ne_zero hprod0 hlv
    · refine ⟨0, ?_⟩
      have hkn : k + 2 * r = 2 * r + k := by omega
      have hcapinj : Function.Injective (capIdx k r) := fun a' b' hab => by
        unfold capIdx at hab; exact Fin.cast_injective _ hab
      have hup' : ∀ a' b', Capelli.blk k r a' < Capelli.blk k r b' →
          l ∘ₗ (fun a' b' => CapelliMinorRestriction.resE (frameE Q E) S hSF (capIdx k r a') (capIdx k r b')) a' b' =
            ψ' a' b' • l := by
        intro a' b' hab
        apply LinearMap.ext
        intro m
        show L (((CapelliMinorRestriction.resE (frameE Q E) S hSF (capIdx k r a') (capIdx k r b') m : S) : D) : H) =
          ψ' a' b' • L ((m : D) : H)
        rw [hLdef]
        exact hup a' b' hab m m.2
      have hWW' : ∀ i j, l ∘ₗ (fun a' b' => CapelliMinorRestriction.resE (frameE Q E) S hSF (capIdx k r a') (capIdx k r b'))
          (Capelli.wIdx k r i) (Capelli.wIdx k r j) = Dk i j ∘ₗ l := by
        intro i j
        apply LinearMap.ext
        intro m
        show L (((CapelliMinorRestriction.resE (frameE Q E) S hSF (capIdx k r (Capelli.wIdx k r i)) (capIdx k r (Capelli.wIdx k r j)) m :
          S) : D) : H) = Dk i j (L ((m : D) : H))
        rw [hLdef]
        exact hWW i j m m.2
      have hB1 := Capelli.capelliB S Vp k r
        (fun a' b' => CapelliMinorRestriction.resE (frameE Q E) S hSF (capIdx k r a') (capIdx k r b')) Dk ψ' l (om - 1)
        (CapelliMinorRestriction.isGlRep_reindex _ (capIdx k r) hcapinj hRE) hr hup' hzero hWW'
      have hcm : Capelli.cminor (fun a' b' => CapelliMinorRestriction.resE (frameE Q E) S hSF (capIdx k r a') (capIdx k r b'))
          Fin.castSucc Fin.succ (om - 1) =
          Capelli.cminor (CapelliMinorRestriction.resE (frameE Q E) S hSF) ((Fin.last (2 * r + k)).succAbove ∘ Fin.cast hkn)
            ((0 : Fin (2 * r + k + 1)).succAbove ∘ Fin.cast hkn) (om - 1) := by
        rw [CapelliMinorRestriction.cminor_reindex _ (capIdx k r) hcapinj]
        congr 1 <;> funext i <;> exact Fin.ext (by simp [capIdx, Fin.succAbove_last])
      rw [CapelliMinorRestriction.cminor_cast _ hkn] at hcm
      have h1 := LinearMap.congr_fun hB1 ⟨(v : D), hvS⟩
      simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
      rw [hcm, hCD, hres] at h1
      rw [h1]
      exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hkap hr)) (smul_ne_zero hprod hlv)
  obtain ⟨j₀, hj₀⟩ := hnz
  refine ⟨Q⁻¹ *ᵥ Pi.single j₀ 1, ?_⟩
  rw [key j₀]
  exact smul_ne_zero (mul_ne_zero hc₀ (pow_ne_zero _ (by norm_num))) hj₀
end ReciprocityTheory.ChartRestriction.DS.Lap
