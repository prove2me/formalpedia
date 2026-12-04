-- Prove2me | solution 1 for GlobalTheory.PlaceInt.chBound_zero_of_isUnit_discr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:29:20.397175+00:00
-- url     : https://prove2.me/submissions/270eb9b3-2895-4fdc-92c1-de60a1bba0b3

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_eb.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigenLiftsOfDirectionsBiext
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_ac.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueBoundOfColumnProducts
import Definitions.hex_b4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeNabValBaseChange
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeExists
import Definitions.hex_f0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeIndependenceHarmonic
import Definitions.hex_35.hex_10.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralOfUnitDiscriminant
import Theorems.hex_48.hex_c0.Thm_GlobalTheory_ChartUnram_isRQ_or_rat
import Theorems.hex_ac.hex_17.Thm_GlobalTheory_ChartUnram_value_mem_rat
import Theorems.hex_ac.hex_1f.Thm_GlobalTheory_ChartUnram_value_mem_idem
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_12.hex_af.Thm_Formalism_L2_Pj_embK_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b3.hex_31.Thm_GlobalTheory_ChartBiext_toK_self
import Theorems.hex_45.hex_0d.Thm_GlobalTheory_FormalCalc_formalExp_zero
import Theorems.hex_5a.hex_9e.Thm_GlobalTheory_FormalCalc_formalLog_one
import Theorems.hex_94.hex_7d.Thm_GlobalTheory_FormalInv_substAlgEquiv_apply
import Theorems.hex_e5.hex_53.Thm_GlobalTheory_FormalInv_substAlgEquiv_symm_apply
import Theorems.hex_71.hex_05.Thm_GlobalTheory_FormalInv_sumFamily_inl
import Theorems.hex_49.hex_3c.Thm_GlobalTheory_FormalInv_sumFamily_inr
import Theorems.hex_2c.hex_17.Thm_GlobalTheory_PlaceInt_chBound_of_columns
import Theorems.hex_f2.hex_ea.Thm_GlobalTheory_PlaceInt_integralBiext_gauge_eig_bound
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_cmHostUnit_add_conj_eq_one
import Theorems.hex_1c.hex_ea.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_inPsi_or
import Theorems.hex_d9.hex_94.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_CVA_not_inPsi_both
import Theorems.hex_86.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_EigA_idem_data
import Theorems.hex_e3.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_nval_nonneg_of_int
import Theorems.hex_62.hex_09.Thm_ReciprocityTheory_ChartRestriction_G_TB_SCPf_nablaL_apply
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
attribute [local simp] GlobalTheory.FormalCalc.formalExp_zero
attribute [local simp] GlobalTheory.FormalCalc.formalLog_one
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_apply
attribute [local simp] GlobalTheory.FormalInv.substAlgEquiv_symm_apply
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inl
attribute [local simp] GlobalTheory.FormalInv.sumFamily_inr
attribute [local simp] ReciprocityTheory.ChartRestriction.G.TB.SCPf.nablaL_apply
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.ChartUnram ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
namespace GlobalTheory.PlaceInt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), IsUnit ((NumberField.discr E : ℤ) : T.V) → ∀ (e : ℕ) (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), ChBound C e 0 w n := by
  intro E _ _ _ H Dw l Xo c _ hstar T io y C hdisc e w n
  refine GlobalTheory.PlaceInt.chBound_of_columns E H Dw l Xo c hstar T io y C e 0 w n fun k P hP f hf => ?_
  letI := io.toAlgebra
  obtain ⟨B, hBT, hB⟩ := GlobalTheory.PlaceInt.integralBiext_gauge_eig_bound E H Dw l Xo c hstar T io y C
  obtain ⟨hg, -, heig, -⟩ := hB B hBT
  obtain ⟨gF, gA, -, -, -, -, gu⟩ := C.gen.1
  have hu : C.ch.uvec = fun ℓ i => algebraMap T.V T.Fr (C.uvecT ℓ i) := funext fun ℓ => funext fun i => gu ℓ i
  rw [hu] at heig
  have eF : B.FK T.Fr = C.ch.B.FK T.Fr := by
    funext i
    change MvPowerSeries.map _ (B.G.F i) = MvPowerSeries.map _ (C.ch.B.G.F i)
    rw [ChartBiext.toK_self, gF, hBT.1]
  have eA : ∀ a, B.actK T.Fr a = C.ch.B.actK T.Fr a := by
    intro a
    funext i
    change MvPowerSeries.map _ (B.A.act a i) = MvPowerSeries.map _ (C.ch.B.A.act a i)
    rw [ChartBiext.toK_self, gA, hBT.2.1]
  have hcc : ∀ τ : E →+* ℂ, ComplexEmbedding.conjugate (ComplexEmbedding.conjugate τ) = τ := fun τ => star_star τ
  have hσ : ∀ (τ : E →+* ℂ) (a : 𝓞 E), (io.comp (embK c (ComplexEmbedding.conjugate τ))) a =
      (io.comp (embK c τ)) (star a) := by
    intro τ a
    refine congrArg io (Subtype.ext ?_)
    change ((embK c _ a : c.F) : ℂ) = ((embK c _ _ : c.F) : ℂ)
    simp only [embK_coe]
    rw [ComplexEmbedding.conjugate_coe_eq, hstar, H.bar_eq, NumberField.IsCMField.complexEmbedding_complexConj]
  have hsep : ∀ τ τ' : E →+* ℂ, τ ≠ τ' → ∃ a, IsUnit ((io.comp (embK c τ)) a - (io.comp (embK c τ')) a) := by
    intro τ τ' hne
    by_contra hall
    push Not at hall
    apply hne
    refine IsFractionRing.ringHom_ext (A := 𝓞 E) fun x => ?_
    have h0 := hall x
    rw [isUnit_iff_ne_zero, not_not, sub_eq_zero] at h0
    have h2 := congrArg (fun z : c.F => (z : ℂ)) (io.injective h0)
    simpa only [embK_coe] using h2
  have key : ∑ mo ∈ P.support, P.coeff mo * ∏ b, B.nabVal T.Fr C.ch.h H.w0 k (f b)
      (fun ℓ j => algebraMap T.V T.Fr (C.uvecT ℓ j)) (MvPolynomial.monomial (colL Dw.mult n mo b) 1) ∈
        (algebraMap T.V T.Fr).range := by
    rcases isRQ_or_rat T with hRQ | ⟨⟨_⟩⟩
    · have hunit : IsUnit (((discr E).natAbs : ℕ) : T.V) := by
        rcases Int.natAbs_eq (discr E) with h | h
        · rwa [h, Int.cast_natCast] at hdisc
        · rw [h, Int.cast_neg, Int.cast_natCast] at hdisc
          simpa using hdisc.neg
      obtain ⟨v, hv⟩ : ∃ v : T.V, algebraMap T.V T.Fr v * (((discr E).natAbs : ℕ) : T.Fr) = 1 := by
        refine ⟨↑hunit.unit⁻¹, ?_⟩
        rw [← map_natCast (algebraMap T.V T.Fr), ← map_mul, hunit.val_inv_mul, map_one]
      have hint : ∀ τ : E →+* ℂ, ∀ x : 𝓞 E, ∃ v : T.V,
          algebraMap T.V T.Fr v = (io.comp (embF c τ)) (algebraMap (𝓞 E) E x) := by
        intro τ x
        obtain ⟨Q, hPm, hPe⟩ := RingOfIntegers.isIntegral_coe x
        refine IsIntegrallyClosed.isIntegral_iff.1 ⟨Q.map (Int.castRingHom T.V), hPm.map _, ?_⟩
        rw [Polynomial.eval₂_map, RingHom.ext_int ((algebraMap T.V T.Fr).comp (Int.castRingHom T.V))
          ((io.comp (embF c τ)).comp (algebraMap ℤ E)), ← Polynomial.hom_eval₂]
        exact (congrArg _ hPe).trans (map_zero _)
      exact value_mem_idem hRQ B C.ch.h hg H.w0 (by rw [hstar]; exact CVA.cmHostUnit_add_conj_eq_one H) k Dw.mult _ hcc (InPsi H)
        (CVA.inPsi_or H) (CVA.not_inPsi_both H) (fun τ => io.comp (embK c τ)) hσ hsep
        (fun τ => EigA.idem_data (io.comp (embF c τ)) (hint τ) v hv) C.uvecT heig n _ P hP f hf
    · exact value_mem_rat B C.ch.h hg H.w0 k Dw.mult _ hcc (InPsi H)
        (CVA.inPsi_or H) (fun τ => io.comp (embK c τ)) hσ hsep C.uvecT heig n _ P hP f hf
  rw [neg_zero, EReal.coe_zero]
  refine nval_nonneg_of_int e ?_
  unfold FB.nabVal FB.hL at key ⊢
  rw [eF, eA] at key
  rw [hu]
  exact key
end GlobalTheory.PlaceInt
