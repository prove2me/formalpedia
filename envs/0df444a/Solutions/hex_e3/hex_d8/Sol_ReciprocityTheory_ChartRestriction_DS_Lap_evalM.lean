-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.evalM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:07:01.702574+00:00
-- url     : https://prove2.me/submissions/3a428f75-6f3d-4eac-9020-90351d70dd1c

import Definitions.hex_4f.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalPB
import Definitions.hex_5c.hex_c0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMF
import Definitions.hex_2a.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SumGammaNnMinus
import Theorems.hex_bc.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_sum_gamma_nnMinus
import Theorems.hex_b2.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_gamma_formula
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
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
import Theorems.hex_72.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorMembership_cminor_mem
import Theorems.hex_6d.hex_ac.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cminor_cast
import Theorems.hex_ff.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cminor_reindex
import Theorems.hex_3e.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cminor_resE
import Theorems.hex_85.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_coefX_add
import Theorems.hex_67.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_coefX_smul
import Theorems.hex_2b.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_cont_of_smoothOnG
import Theorems.hex_85.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_frameGl
import Theorems.hex_1d.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_gen_stable
import Theorems.hex_59.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_gen_stable_frame
import Theorems.hex_e4.hex_a7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_isGlRep_reindex
import Theorems.hex_c0.hex_8e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_isGlRep_resE
import Theorems.hex_bb.hex_66.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_le_gen
import Theorems.hex_fe.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_per_add
import Theorems.hex_87.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_per_smul
import Theorems.hex_64.hex_69.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CapelliMinorRestriction_per_sum
import Theorems.hex_76.hex_05.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_capelliB
import Theorems.hex_c6.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_whittakerZeroStatement
import Theorems.hex_3e.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugateTransportSingles_per_add
import Theorems.hex_64.hex_8a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugateTransportSingles_per_tMapD_single
import Theorems.hex_3e.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugateTransportSingles_tMapD_single
import Theorems.hex_6e.hex_ae.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ConjugateTransportSingles_tMapD_sum
import Theorems.hex_c6.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_cast
import Theorems.hex_67.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_EvalC_cminor_reindex
import Theorems.hex_89.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_hpk_mul_self
import Theorems.hex_5d.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_ExponentialSlopeDerivatives_inv_mul_of_UH
import Theorems.hex_98.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_ColStd_mul
import Theorems.hex_f8.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportGeo_MidM_mul
import Theorems.hex_49.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_frameLaw
import Theorems.hex_94.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_per_spec
import Theorems.hex_a1.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tMapD_spec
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
theorem _root_.solution : EvalMStatement := by
  intro k r ε u lam h H _ _ _ σ D E V T μ ι hσ hder hV hcas hK hμ hcoef hp hq hgap hHC hgapl z c Vp _ _ _
    π μW μN P hP hB x₀ w v ξ s g hx₀ hg hu hne
  obtain ⟨g₀, Dk, ψ', hfr, hlU, hψ0, hκ, hlW, hCD⟩ := frameLaw k r ε u lam h H σ D E V T μ ι hσ hder hV hcas
    hK hμ hcoef hp hq hgap hHC hgapl z c Vp π μW μN P hP hB x₀ w ξ g hx₀ hg
  have hPer := per_spec k r ε u h z c Vp π μW μN P hP hB hp hq hgap
  obtain ⟨hWb, hTz, hc, hHCW, hW, hN⟩ := hB
  have hE : IsGlRep E := hder.glRep
  have hPd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.1
  have hH2 := ExponentialSlopeDerivatives.hpk_mul_self k r
  have hgd : IsUnit g.det := Matrix.isUnit_det_of_left_inverse (ExponentialSlopeDerivatives.inv_mul_of_UH hH2 hg)
  have hg₀d : IsUnit g₀.det := Matrix.isUnit_det_of_left_inverse (ExponentialSlopeDerivatives.inv_mul_of_UH hH2 hfr.1)
  set Q : Mat k r := g₀⁻¹ * g * P⁻¹ with hQdef
  have hQd : IsUnit Q.det := by
    rw [hQdef, Matrix.det_mul, Matrix.det_mul]
    exact ((Matrix.isUnit_nonsing_inv_det g₀ hg₀d).mul hgd).mul (Matrix.isUnit_nonsing_inv_det P hPd)
  have hQ1 : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQd
  have hQ2 : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQd
  set j₀ : Fin (2 * r + k + 1) := if r = 0 then Fin.last _ else 0 with hj₀
  obtain ⟨c₀, hc₀, hβ⟩ := gamma_formula P z hTz g g₀ hfr hg₀d hPd
  rw [← hQdef, ← hj₀] at hβ
  set ψ := Formalism.MainNotions.S.psiGen k r z c with hψdef
  set wH : H := ((w : D) : H) with hwH
  let L : H → Vp := fun m => per P μW μN ψ π (coefX σ x₀ wH m) ξ g
  have hInt : ∀ f : Fin (2 * r + k + 1) → D, (∀ c', f c' ∈ genSub E V) →
      Integrable (perI P ψ π (tMapD σ (xJ P z) x₀ wH (fun c' => ((f c' : D) : H))) ξ g) (μW.prod μN) := by
    intro f hf
    obtain ⟨hsm, -, hbd⟩ := tMapD_spec k r ε lam h H σ D E V T μ ι hσ hder hV hcas hK hμ hcoef hp hq hgap
      hHC hgapl (xJ P z) x₀ w hx₀ f hf
    obtain ⟨C, hC⟩ := hbd []
    exact hPer.1 _ C (cont_of_smoothOnG hsm.1) (fun g' hg' => hC g' hg') g hg ξ
  have hsing : ∀ (d : Fin (2 * r + k + 1)) (m : D),
      (fun c' => (((Pi.single d m : Fin (2 * r + k + 1) → D) c' : D) : H)) = Pi.single d (m : H) := by
    intro d m; funext c'
    by_cases hcd : c' = d
    · subst hcd; simp
    · simp [Pi.single_eq_of_ne hcd]
  have hsingM : ∀ (d : Fin (2 * r + k + 1)) (m : D), m ∈ genSub E V →
      ∀ c', (Pi.single d m : Fin (2 * r + k + 1) → D) c' ∈ genSub E V := by
    intro d m hm c'
    by_cases hcd : c' = d
    · subst hcd; simpa using hm
    · simp [Pi.single_eq_of_ne hcd]
  have hper1 : ∀ (d : Fin (2 * r + k + 1)) (m : H),
      per P μW μN ψ π (tMapD σ (xJ P z) x₀ wH (Pi.single d m)) ξ g = (c₀ * Q⁻¹ d j₀) • L m := by
    intro d m
    rw [ConjugateTransportSingles.per_tMapD_single σ z hWb P hPd μW μN hW hN ψ π x₀ wH d m ξ g hg, hβ d]
  have hIntS : ∀ (d : Fin (2 * r + k + 1)) (m : D), m ∈ genSub E V →
      Integrable (perI P ψ π (tMapD σ (xJ P z) x₀ wH (Pi.single d (m : H))) ξ g) (μW.prod μN) := by
    intro d m hm
    have := hInt _ (hsingM d m hm)
    rwa [hsing] at this
  obtain ⟨d₀, hd₀⟩ : ∃ d₀, Q⁻¹ d₀ j₀ ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have := congrFun (congrFun hQ1 j₀) j₀
    simp [Matrix.mul_apply, hcon] at this
  have hβ0 : c₀ * Q⁻¹ d₀ j₀ ≠ 0 := mul_ne_zero hc₀ hd₀
  have hadd : ∀ m₁ m₂ : D, m₁ ∈ genSub E V → m₂ ∈ genSub E V →
      L ((m₁ : H) + (m₂ : H)) = L m₁ + L m₂ := by
    intro m₁ m₂ h₁ h₂
    refine smul_right_injective Vp hβ0 ?_
    dsimp only
    rw [smul_add, ← hper1, ← hper1, ← hper1]
    have e : tMapD σ (xJ P z) x₀ wH (Pi.single d₀ ((m₁ : H) + (m₂ : H))) = fun G =>
        tMapD σ (xJ P z) x₀ wH (Pi.single d₀ (m₁ : H)) G + tMapD σ (xJ P z) x₀ wH (Pi.single d₀ (m₂ : H)) G := by
      funext G
      simp only [ConjugateTransportSingles.tMapD_single, coefX_add, mul_add]
    rw [e]
    exact per_add P μW μN ψ π _ _ ξ g (hIntS d₀ m₁ h₁) (hIntS d₀ m₂ h₂)
  have hsmul : ∀ (a : ℂ) (m : H), L (a • m) = a • L m := by
    intro a m
    show per P μW μN ψ π (coefX σ x₀ wH (a • m)) ξ g = _
    rw [show coefX σ x₀ wH (a • m) = fun G => a * coefX σ x₀ wH m G from funext (coefX_smul σ x₀ wH m a)]
    exact per_smul P μW μN ψ π _ a ξ g
  let lin : genSub E V →ₗ[ℂ] Vp :=
    { toFun := fun m => L ((m : D) : H)
      map_add' := fun m₁ m₂ => by
        simp only [Submodule.coe_add]
        exact hadd _ _ m₁.2 m₂.2
      map_smul' := fun a m => by
        simp only [Submodule.coe_smul, RingHom.id_apply]
        exact hsmul a _ }
  set om : ℂ := ((-(LemK.thV lam s) : ℝ) : ℂ) with hom
  refine ⟨Q (Fin.last _), ?_⟩
  have hv : (v : D) ∈ genSub E V := le_gen E V v.2
  have hnn : ∀ d, Capelli.nnMinus E (Q (Fin.last _)) om (v : D) d ∈ genSub E V := by
    intro d
    unfold Capelli.nnMinus
    exact Submodule.sum_mem _ fun c' _ => Submodule.smul_mem _ _
      (CapelliMinorMembership.cminor_mem (fun a b x hx => gen_stable E V a b hx) _ _ _ _ hv)
  have hexp : per P μW μN ψ π (tMapD σ (xJ P z) x₀ wH
      (fun c' => ((Capelli.nnMinus E (Q (Fin.last _)) om (v : D) c' : D) : H))) ξ g =
      L (((∑ d, (c₀ * Q⁻¹ d j₀) • Capelli.nnMinus E (Q (Fin.last _)) om (v : D) d : D)) : H) := by
    rw [show tMapD σ (xJ P z) x₀ wH
        (fun c' => ((Capelli.nnMinus E (Q (Fin.last _)) om (v : D) c' : D) : H)) = fun G =>
        ∑ d, tMapD σ (xJ P z) x₀ wH
          (Pi.single d ((Capelli.nnMinus E (Q (Fin.last _)) om (v : D) d : D) : H)) G
        from funext (ConjugateTransportSingles.tMapD_sum σ (xJ P z) x₀ wH _)]
    rw [per_sum P μW μN ψ π Finset.univ _ ξ g (fun d _ => hIntS d _ (hnn d))]
    simp_rw [hper1]
    have hco : (((∑ d, (c₀ * Q⁻¹ d j₀) •
        (⟨_, hnn d⟩ : genSub E V) : genSub E V)) : D) =
        ∑ d, (c₀ * Q⁻¹ d j₀) • Capelli.nnMinus E (Q (Fin.last _)) om (v : D) d := by
      simp
    rw [← hco]
    show _ = lin _
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [hexp, sum_gamma_nnMinus (2 * r + k) E hE Q hQ2 c₀ j₀ om (v : D), Submodule.coe_smul, hsmul]
  refine smul_ne_zero (mul_ne_zero hc₀ (pow_ne_zero _ (by norm_num))) ?_
  have hinj : Function.Injective (capIdx k r) := fun a b hab =>
    Fin.ext (by simpa [capIdx] using congrArg Fin.val hab)
  have hS₃ : ∀ a b, ∀ x ∈ genSub E V,
      (fun a b => frameE Q E (capIdx k r a) (capIdx k r b)) a b x ∈ genSub E V :=
    fun a b x hx => gen_stable_frame E V Q _ _ hx
  have hfac : ∀ j : Fin k, (om - (r : ℂ)) + ((u j : ℝ) : ℂ) - ((k : ℂ) - 1) / 2 ≠ 0 := by
    intro j
    have e : (om - (r : ℂ)) + ((u j : ℝ) : ℂ) - ((k : ℂ) - 1) / 2 = (((u j - lam s + 1 / 2) : ℝ) : ℂ) := by
      simp only [hom, LemK.thV]
      push_cast
      ring
    rw [e, Complex.ofReal_ne_zero]
    intro h0
    exact hu j (by linarith)
  have hvL : lin ⟨(v : D), hv⟩ ≠ 0 := hne
  by_cases hr : r = 0
  · have hj : j₀ = Fin.last _ := by rw [hj₀, if_pos hr]
    rw [hj]
    have hk0 : k + 1 = 2 * r + k + 1 := by omega
    have hinj0 : Function.Injective (Fin.cast hk0) := Fin.cast_injective hk0
    have hS₀ : ∀ a b, ∀ x ∈ genSub E V,
        (fun a b => frameE Q E (Fin.cast hk0 a) (Fin.cast hk0 b)) a b x ∈ genSub E V :=
      fun a b x hx => gen_stable_frame E V Q _ _ hx
    have hD0 : ∀ i j, lin ∘ₗ resE (fun a b => frameE Q E (Fin.cast hk0 a) (Fin.cast hk0 b)) (genSub E V) hS₀
        (Fin.castSucc i) (Fin.castSucc j) = Dk i j ∘ₗ lin := by
      intro i j
      have ei : ∀ i : Fin k, Fin.cast hk0 (Fin.castSucc i) = capIdx k r (Capelli.wIdx k r i) := by
        intro i; apply Fin.ext; simp [capIdx, Capelli.wIdx]; omega
      refine LinearMap.ext fun m => ?_
      have := hlW i j (m : D) m.2
      rw [← ei, ← ei] at this
      exact this
    have hB := Capelli.whittakerZeroStatement (genSub E V) Vp k
      (resE (fun a b => frameE Q E (Fin.cast hk0 a) (Fin.cast hk0 b)) (genSub E V) hS₀) Dk lin om hD0
    have hB' := congrArg (fun f => f (⟨(v : D), hv⟩ : genSub E V)) hB
    simp only [LinearMap.comp_apply] at hB'
    have eC : (Fin.cast hk0 ∘ Fin.castSucc : Fin k → Fin (2 * r + k + 1)) =
        (Fin.last (2 * r + k)).succAbove ∘ Fin.cast (by omega : k = 2 * r + k) := by
      funext i; apply Fin.ext; simp [Fin.succAbove_last]
    have hLHS : L ((Capelli.cminor (frameE Q E) (Fin.last (2 * r + k)).succAbove
        (Fin.last (2 * r + k)).succAbove om (v : D) : D) : H) =
        lin (Capelli.cminor (resE (fun a b => frameE Q E (Fin.cast hk0 a) (Fin.cast hk0 b)) (genSub E V) hS₀)
          Fin.castSucc Fin.castSucc om ⟨(v : D), hv⟩) := by
      show _ = L (((Capelli.cminor (resE (fun a b => frameE Q E (Fin.cast hk0 a) (Fin.cast hk0 b)) (genSub E V) hS₀)
          Fin.castSucc Fin.castSucc om ⟨(v : D), hv⟩ : genSub E V) : D) : H)
      rw [cminor_resE, cminor_reindex (frameE Q E) (Fin.cast hk0) hinj0, eC, cminor_cast]
    rw [hLHS, hB', hCD]
    refine smul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => ?_) hvL
    have := hfac j
    simpa [hr] using this
  · have hj : j₀ = 0 := by rw [hj₀, if_neg hr]
    rw [hj]
    have hrp : 0 < r := Nat.pos_of_ne_zero hr
    have hl : ∀ a b, Capelli.blk k r a < Capelli.blk k r b →
        lin ∘ₗ resE (fun a b => frameE Q E (capIdx k r a) (capIdx k r b)) (genSub E V) hS₃ a b = ψ' a b • lin :=
      fun a b hab => LinearMap.ext fun m => hlU a b hab (m : D) m.2
    have hD : ∀ i j, lin ∘ₗ resE (fun a b => frameE Q E (capIdx k r a) (capIdx k r b)) (genSub E V) hS₃
        (Capelli.wIdx k r i) (Capelli.wIdx k r j) = Dk i j ∘ₗ lin :=
      fun i j => LinearMap.ext fun m => hlW i j (m : D) m.2
    have hGl : IsGlRep (resE (fun a b => frameE Q E (capIdx k r a) (capIdx k r b)) (genSub E V) hS₃) :=
      isGlRep_resE _ _ _ (isGlRep_reindex (frameE Q E) (capIdx k r) hinj (frameGl Q E hQ1 hQ2 hE))
    have hB := Capelli.capelliB (genSub E V) Vp k r
      (resE (fun a b => frameE Q E (capIdx k r a) (capIdx k r b)) (genSub E V) hS₃) Dk ψ' lin om hGl hrp
      hl hψ0 hD
    have hB' := congrArg (fun f => f (⟨(v : D), hv⟩ : genSub E V)) hB
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hB'
    have hcast : k + 2 * r = 2 * r + k := by omega
    have eC : (capIdx k r ∘ Fin.castSucc : Fin (k + 2 * r) → Fin (2 * r + k + 1)) =
        (Fin.last (2 * r + k)).succAbove ∘ Fin.cast hcast := by
      funext i; apply Fin.ext; simp [capIdx, Fin.succAbove_last]
    have eS : (capIdx k r ∘ Fin.succ : Fin (k + 2 * r) → Fin (2 * r + k + 1)) =
        (0 : Fin (2 * r + k + 1)).succAbove ∘ Fin.cast hcast := by
      funext i; apply Fin.ext; simp [capIdx, Fin.succAbove_zero]
    have hLHS : L ((Capelli.cminor (frameE Q E) (Fin.last (2 * r + k)).succAbove
        (0 : Fin (2 * r + k + 1)).succAbove om (v : D) : D) : H) =
        lin (Capelli.cminor (resE (fun a b => frameE Q E (capIdx k r a) (capIdx k r b)) (genSub E V) hS₃)
          Fin.castSucc Fin.succ om ⟨(v : D), hv⟩) := by
      show _ = L (((Capelli.cminor (resE (fun a b => frameE Q E (capIdx k r a) (capIdx k r b)) (genSub E V) hS₃)
          Fin.castSucc Fin.succ om ⟨(v : D), hv⟩ : genSub E V) : D) : H)
      rw [cminor_resE, cminor_reindex (frameE Q E) (capIdx k r) hinj, eC, eS, cminor_cast]
    rw [hLHS, hB', hCD]
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hκ hrp))
      (smul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hfac j) hvL)
end ReciprocityTheory.ChartRestriction.DS.Lap
