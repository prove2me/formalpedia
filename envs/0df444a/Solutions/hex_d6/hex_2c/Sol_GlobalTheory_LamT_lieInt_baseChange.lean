-- Prove2me | solution 1 for GlobalTheory.LamT.lieInt_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:22.957492+00:00
-- url     : https://prove2.me/submissions/f62d7710-3ccb-4715-af5b-3634f4a58e7c

import Mathlib
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_ed.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CommonEigenvectorsFlatBaseChange
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_25.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_BaseNorm
import Definitions.hex_19.hex_52.Def_Formalism_LocalToGlobal_ProjectiveLattices_L2DefiniteCuspForms
import Definitions.hex_c1.hex_95.Def_Formalism_LocalToGlobal_ProjectiveLattices_NonnegIffOfLiesTotal
import Definitions.hex_5b.hex_fc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NonemptyUnitAt
import Definitions.hex_56.hex_9a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_NonvanishingNearMaximum
import Definitions.hex_08.hex_33.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralEigenbasisBaseChangeDvr
import Theorems.hex_82.hex_1e.Thm_GlobalTheory_LamT_LieIntBC_flat_of_inj
import Theorems.hex_c8.hex_2b.Thm_GlobalTheory_LamT_LieIntBC_eig_flat
import Theorems.hex_88.hex_78.Thm_GlobalTheory_LamT_LieIntBC_exists_charts
import Theorems.hex_97.hex_64.Thm_GlobalTheory_LamT_LieIntBC_dual_alg
import Theorems.hex_a5.hex_2d.Thm_GlobalTheory_LamT_LieIntBC_dual_comp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_24.Thm_Formalism_L2_Pj_LieRel_comb_iff
import Theorems.hex_13.hex_a6.Thm_Formalism_L2_Pj_LieRel_cvV_left
import Theorems.hex_d4.hex_24.Thm_Formalism_L2_Pj_LieRel_eigV_iff
import Theorems.hex_87.hex_79.Thm_Formalism_L2_Pj_LieRel_isTan_cvV
import Theorems.hex_9f.hex_a4.Thm_Formalism_L2_Pj_LieRel_tan_eq_cvV
import Theorems.hex_d0.hex_cd.Thm_Formalism_L2_Pj_int_val
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext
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
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.LamCM Formalism.L2.Pj
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.Frames GlobalTheory.LamT
open GlobalTheory GlobalTheory.LamT
open LieIntBC Formalism.L2.Pj.LieRel
open ReciprocityTheory.ChartRestriction.G.Chart (tvec tmap tvec_inj isTan_tvec tvec_tmap)
namespace GlobalTheory.LamT
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), ∀ (T T' : CDVR) (ψ : T.V →+* T'.V) (i : T.Fr →+* T'.Fr), (algebraMap T'.V T'.Fr).comp ψ = i.comp (algebraMap T.V T.Fr) → ∀ (x : Sp T.Fr ⟶ Xo.X) (x' : Sp T'.Fr ⟶ Xo.X) (G : PAT H (Sp T.V)) (G' : PAT H (Sp T'.V)) (t : SAB H (Sp T.Fr)) (t' : SAB H (Sp T'.Fr)) (m1 : SABMap t Xo.univ.t x) (m2 : SABMap t G.t (spMap (algebraMap T.V T.Fr))) (m1' : SABMap t' Xo.univ.t x') (m2' : SABMap t' G'.t (spMap (algebraMap T'.V T'.Fr))) (n : SABMap G'.t G.t (spMap ψ)) (n' : SABMap t' t (spMap i)), x' = spMap i ≫ x → m1'.φ = n'.φ ≫ m1.φ → m2'.φ ≫ n.φ = n'.φ ≫ m2.φ → ∀ (io : c.F →+* T.Fr) (u : ∀ τ : E →+* ℂ, Fin (Dw.mult τ) → (Sp (DualNumber T.Fr) ⟶ Xo.univ.t.G.left)), LieInt T io m1 m2 u → LieInt T' (i.comp io) m1' m2' (fun τ k => spMap (Formalism.L2.Pj.dualMap i) ≫ u τ k) := by
  intro E _ _ _ H Dw l Xo c T T' ψ i hψ x x' G G' t t' m1 m2 m1' m2' n n' hx h1 h2 io u hu
  obtain ⟨ub, ht, he, hb, hu⟩ := hu
  have := G.t.semi.smooth
  have : ∀ a, IsMonHom (G.t.act.act a) := G.t.act.hom
  have : ∀ a, IsMonHom (G'.t.act.act a) := G'.t.act.hom
  have hψ' : ∀ z, algebraMap T'.V T'.Fr (ψ z) = i (algebraMap T.V T.Fr z) := fun z => RingHom.congr_fun hψ z
  have hinj : Function.Injective ψ := fun a b hab =>
    IsFractionRing.injective T.V T.Fr (i.injective (by rw [← hψ', ← hψ', hab]))
  let _ := ψ.toAlgebra
  have : Module.Flat T.V T'.V := flat_of_inj hinj
  obtain ⟨N, xc, xc', hxc, hxc', hcomp⟩ := exists_charts ψ n.cart
  have hM : ∀ (a : 𝓞 E) (cc : Fin N → T.V),
      tmap hxc' (G'.t.act.act a) (ψ ∘ cc) = ψ ∘ tmap hxc (G.t.act.act a) cc := by
    intro a cc
    apply tvec_inj hxc'
    rw [tvec_tmap hxc']
    refine Over.OverMorphism.ext (n.cart.1.hom_ext ?_ ((Over.w _).trans (Over.w _).symm))
    rw [hcomp, tvec_tmap hxc, Over.comp_left, Over.comp_left, Category.assoc, n.act, ← Category.assoc, hcomp,
      Category.assoc]
  choose χ hχ using fun τ a => int_val c T io τ a
  have hχ' : ∀ τ a, algebraMap T'.V T'.Fr (ψ (χ τ a)) = (i.comp io) (embK c τ a) := fun τ a => by
    rw [hψ', hχ]; rfl
  have eig : ∀ τ cc, IsEigV c io G.t τ (cvV (tvec (x := xc) cc)) ↔
      ∀ a, tmap hxc (G.t.act.act a) cc = χ τ a • cc := fun τ cc =>
    ⟨fun h a => (eigV_iff hxc _ cc _).1 (h a _ (hχ τ a)), fun h a z hz => by
      obtain rfl : z = χ τ a := IsFractionRing.injective T.V T.Fr (hz.trans (hχ τ a).symm)
      exact (eigV_iff hxc _ cc _).2 (h a)⟩
  have eig' : ∀ τ cc, IsEigV c (i.comp io) G'.t τ (cvV (tvec (x := xc') cc)) ↔
      ∀ a, tmap hxc' (G'.t.act.act a) cc = ψ (χ τ a) • cc := fun τ cc =>
    ⟨fun h a => (eigV_iff hxc' _ cc _).1 (h a _ (hχ' τ a)), fun h a z hz => by
      obtain rfl : z = ψ (χ τ a) := IsFractionRing.injective T'.V T'.Fr (hz.trans (hχ' τ a).symm)
      exact (eigV_iff hxc' _ cc _).2 (h a)⟩
  choose b hbe using fun τ k => tan_eq_cvV hxc (ht τ k)
  obtain rfl : ub = fun τ k => cvV (tvec (x := xc) (b τ k)) := funext fun τ => funext fun k => hbe τ k
  have hbe' : ∀ τ k a, tmap hxc (G.t.act.act a) (b τ k) = χ τ a • b τ k := fun τ k => (eig τ _).1 (he τ k)
  refine ⟨fun τ k => cvV (tvec (x := xc') (ψ ∘ b τ k)), fun τ k => isTan_cvV (isTan_tvec hxc' _),
    fun τ k => (eig' τ _).2 fun a => ?_, fun τ w hw hwe => ?_, fun τ k => ?_⟩
  · rw [hM, hbe']
    funext j
    simp
  · obtain ⟨cc, rfl⟩ := tan_eq_cvV hxc' hw
    simp only [comb_iff hxc']
    refine eig_flat (fun a => tmap hxc (G.t.act.act a)) (χ τ) (fun a => tmap hxc' (G'.t.act.act a)) hM (b τ)
      (hbe' τ) (fun z hz => ?_) cc ((eig' τ cc).1 hwe)
    have := hb τ _ (isTan_cvV (isTan_tvec hxc z)) ((eig τ z).2 hz)
    simpa only [comb_iff hxc] using this
  · obtain ⟨u', hu1, hu2⟩ := hu τ k
    have w0 : u' ≫ t.G.hom = spMap (algebraMap T.Fr (DualNumber T.Fr)) := by
      have : Mono (spMap (algebraMap T.V T.Fr)) := by
        have : Epi (CommRingCat.ofHom (algebraMap T.V T.Fr)) :=
          IsLocalization.epi (nonZeroDivisors T.V) T.Fr
        exact inferInstanceAs (Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap T.V T.Fr)).op))
      rw [← cancel_mono (spMap (algebraMap T.V T.Fr)), Category.assoc, ← m2.cart.1.w, ← Category.assoc]
      erw [hu2]
      rw [Category.assoc, Over.w]
      exact dual_alg _
    have w1 : (spMap (Formalism.L2.Pj.dualMap i) ≫ u') ≫ t.G.hom =
        spMap (algebraMap T'.Fr (DualNumber T'.Fr)) ≫ spMap i := by
      rw [Category.assoc, w0, dual_alg]
    have l1 : n'.cart.1.lift _ _ w1 ≫ n'.φ = spMap (Formalism.L2.Pj.dualMap i) ≫ u' := n'.cart.1.lift_fst _ _ _
    have l2 := n'.cart.1.lift_snd _ _ w1
    refine ⟨n'.cart.1.lift _ _ w1, ?_, n.cart.1.hom_ext ?_ ?_⟩
    · rw [h1, ← Category.assoc, l1, Category.assoc, hu1]
    · change (_ ≫ m2'.φ) ≫ n.φ = (_ ≫ _) ≫ n.φ
      rw [Category.assoc, h2, ← Category.assoc, l1, Category.assoc, hu2, cvV_left, cvV_left, Category.assoc, hcomp,
        ← Category.assoc, ← Category.assoc, dual_comp, dual_comp, hψ]
    · rw [Category.assoc, m2'.cart.1.w, ← Category.assoc, l2, Category.assoc, Over.w]
      exact (dual_alg _).symm
end GlobalTheory.LamT
