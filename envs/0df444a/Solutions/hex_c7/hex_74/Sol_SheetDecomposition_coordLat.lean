-- Prove2me | solution 1 for SheetDecomposition.coordLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:19:58.47045+00:00
-- url     : https://prove2.me/submissions/e0a2f939-84a3-4ce3-8f05-ac3935c5b25a

import Definitions.hex_d3.hex_02.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushDefs
import Definitions.hex_8c.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeLatticeComparison
import Definitions.hex_27.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsCompatibleGeneric
import Definitions.hex_db.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConstantsGenericPointStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_6a.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelDominantHodgeStatement
import Definitions.hex_dd.hex_90.Def_Development_WeilBound_CoreStatements_VolumeEquality_DegPushLat
import Theorems.hex_34.hex_e8.Thm_SheetDecomposition_cst_eq
import Theorems.hex_b8.hex_e3.Thm_SheetDecomposition_lat_core
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_44.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_ChCoh_IsU_mul
import Theorems.hex_3c.hex_e9.Thm_GlobalTheory_CompanionTheory_Ar_ChCoh_IsU_one
import Theorems.hex_81.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_one
import Theorems.hex_44.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptStalk_main
import Theorems.hex_85.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_CptStalk_map_act
import Theorems.hex_84.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibreCurve_HasDeg_mul
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_c2.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_LieBaseChange_existsUnique_semilinear_lifts
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_99.hex_09.Thm_GlobalTheory_CompanionTheory_Ar_LieMove_main
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_lieModel_pullback
import Theorems.hex_40.hex_44.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_main
import Theorems.hex_4b.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_LiePull_semilin
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_16.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_DenseBoundedHeight_main_ceffa8c3cb8a
import Theorems.hex_d5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_FlagDegreeBound_main_c285503dc839
import Theorems.hex_3f.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HeightComparison_main_8fc8dea37d05
import Theorems.hex_37.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HeightLocalAgreement_main_14aba6ee240a
import Theorems.hex_e8.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_HeightLowerBound_main_c866561b889f
import Theorems.hex_fe.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HeightMetricChange_main_30d437697d28
import Theorems.hex_5d.hex_93.Thm_P2M_GroundTheory_Heights__Heights_HeightPullback_main_476a90b751d6
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_63.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_SlopeMaxExtension_main_237ef5e070df
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_bf.hex_5d.Thm_UpperTheory_Reformulated_B_Ydc3_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply


section
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H} {Xo : Moduli D l}
  {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {Ω₀ : Type} [Field Ω₀] {ξ₀ : Sp Ω₀ ⟶ Y.X} {Li₀ : Type}
  [AddCommGroup Li₀] [Module Ω₀ Li₀] (M₀ : LieModel Y.t.G ξ₀ Li₀) (ρ₀ : 𝓞 E →+* Module.End Ω₀ Li₀) (cst₀ : c.F →+* Ω₀)
  (b : ∀ s, Fin (labelRk D s) → Li₀)
variable {S : Finset ℕ} {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
end
private theorem coordLat_lemma {S : Scheme} {R : Type} [CommRing R] {G : Over S} [GrpObj G]
    {x : Spec (CommRingCat.of R) ⟶ S} {V : Type} [AddCommGroup V] [Module R V] (M : LieModel G x V)
    {O : Type} [CommRing O] (act : OAct O G) : ∃ ρ : O →+* Module.End R V, M.IsActOf act.act ρ := by
  have htan : ∀ (a : O) (e : V), IsTanAt G x (M.pt e ≫ act.act a) := by
    intro a e
    haveI := act.hom a
    have h1 := M.tan e
    simp only [IsTanAt] at h1 ⊢
    rw [Over.comp_left, ← Category.assoc, h1, ← Over.comp_left, MonObj.one_comp]
  choose F hF using fun a e => M.onto _ (htan a e)
  have hadd : ∀ a e e', F a (e + e') = F a e + F a e' := by
    intro a e e'
    haveI := act.hom a
    apply M.inj
    rw [hF, M.add, M.add, hF, hF, MonObj.mul_comp]
  have hsmul : ∀ a (r : R) e, F a (r • e) = r • F a e := by
    intro a r e
    apply M.inj
    apply Over.OverMorphism.ext
    simp only [hF, Over.comp_left, M.smul, Category.assoc]
  let L : O → Module.End R V := fun a =>
    { toFun := F a, map_add' := hadd a, map_smul' := hsmul a }
  have hL : ∀ a e, M.pt (L a e) = M.pt e ≫ act.act a := hF
  have hone : L 1 = 1 := by
    ext e
    apply M.inj
    rw [hL, act.one, Category.comp_id]
    rfl
  have hmul : ∀ a b, L (a * b) = L a * L b := by
    intro a b
    ext e
    apply M.inj
    rw [Module.End.mul_apply, hL, hL, hL, show a * b = b * a from mul_comm a b, act.mul, Category.assoc]
  have haddL : ∀ a b, L (a + b) = L a + L b := by
    intro a b
    ext e
    apply M.inj
    rw [LinearMap.add_apply, M.add, hL, hL, hL, act.add, MonObj.comp_mul]
  have hzero : L 0 = 0 := by
    have h := haddL 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  exact ⟨{ toFun := L, map_one' := hone, map_mul' := hmul, map_zero' := hzero, map_add' := haddL },
    fun a e => hL a e⟩
private theorem coordLat_lemma_2 {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme}
    {t : SAB H X} {t' : SAB H X'} {f : X' ⟶ X} (m : SABMap t' t f) {Ω₀ Ω : Type} [Field Ω₀] [Field Ω]
    {ξ₀ : Sp Ω₀ ⟶ X} {ξ : Sp Ω ⟶ X'} {ψ : Ω₀ →+* Ω} {V V' : Type} [AddCommGroup V] [Module Ω₀ V]
    [AddCommGroup V'] [Module Ω V'] (M₀ : LieModel t.G ξ₀ V) (M : LieModel t'.G ξ V')
    (hd : GlobalTheory.CompanionTheory.Ar.Dominates ξ ξ₀ f ψ) :
    ∃ j : V →+ V', ∀ e, (M.pt (j e)).left ≫ m.φ = spMap (dualMap ψ) ≫ (M₀.pt e).left := by
  obtain ⟨Mp, hMp⟩ := (LiePull.lieModel_pullback _ _ _ _ f m.φ m.cart Ω ξ V').2 M
  have key : ∀ x₂ : Sp Ω ⟶ X, ξ ≫ f = x₂ →
      ∃ Mq : LieModel t.G x₂ V', ∀ e, (Mq.pt e).left = (Mp.pt e).left := by
    rintro x₂ rfl
    exact ⟨Mp, fun _ => rfl⟩
  obtain ⟨Mq, hMq⟩ := key (spMap ψ ≫ ξ₀) hd
  obtain ⟨j, hj, -⟩ := LieBaseChange.existsUnique_semilinear_lifts X t.G Ω₀ Ω ψ ξ₀ V V' M₀ Mq
  refine ⟨j.toAddMonoidHom, fun e => ?_⟩
  have h1 := hj e
  simp only [LieModel.Lifts, Category.comp_id] at h1
  change (M.pt (j e)).left ≫ m.φ = _
  rw [hMp, ← hMq, h1]
end SheetDecomposition
end
end

set_option autoImplicit false
noncomputable section
open SheetDecomposition
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.CptStalk
namespace SheetDecomposition
theorem _root_.solution : CoordLat := by
  intro E _ _ _ H D l Xo c Y S' Ω' _ K' _ J' _ y' 𝔐' Fl b hb
  haveI : FiniteDimensional ℚ c.F := c.fin
  haveI : NumberField c.F := ⟨⟩
  haveI : CharZero 𝔐'.Ω₀ := (RingHom.charZero_iff 𝔐'.fn.injective).mpr
    ((RingHom.charZero_iff 𝔐'.cst.injective).mp inferInstance)
  obtain ⟨ρ₀, hact⟩ := coordLat_lemma Fl.M₀ Y.t.act
  have hβ : Function.Injective (algebraMap (𝓞 c.F) c.F) := IsFractionRing.injective _ _
  obtain ⟨r, hr⟩ : ∃ r : 𝓞 c.F →+* 𝔐'.Ω₀, 𝔐'.ξ₀ ≫ Y.s = spMap r :=
    ⟨(Spec.preimage (𝔐'.ξ₀ ≫ Y.s)).hom, by simp [spMap, Spec.map_preimage]⟩
  have hfr : 𝔐'.fn.comp r = 𝔐'.cst.comp (algebraMap (𝓞 c.F) c.F) := by
    have h1 := 𝔐'.cst_over
    rw [← Category.assoc, 𝔐'.fn_over, Category.assoc, hr] at h1
    simp only [spMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h1
    have h2 := congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
    simpa using h2
  have hrinj : Function.Injective r := by
    have h1 : Function.Injective (𝔐'.fn.comp r) := by
      rw [hfr]
      exact 𝔐'.cst.injective.comp hβ
    exact Function.Injective.of_comp h1
  let cst₀ : c.F →+* 𝔐'.Ω₀ := IsFractionRing.lift hrinj
  have hcst₀ : cst₀.comp (algebraMap (𝓞 c.F) c.F) = r :=
    RingHom.ext fun x => IsFractionRing.lift_algebraMap hrinj x
  have hs : 𝔐'.ξ₀ ≫ Y.s = spMap (cst₀.comp (algebraMap (𝓞 c.F) c.F)) := by
    rw [hcst₀]
    exact hr
  have hcst' : 𝔐'.fn.comp cst₀ = 𝔐'.cst := cst_eq (cst₀ := cst₀) 𝔐' 𝔐'.fn 𝔐'.fn_over hs
  have hsemi : ∀ (a : 𝔐'.Ω₀) (e : Fl.Li₀), Fl.j (a • e) = 𝔐'.fn a • Fl.j e :=
    LiePull.semilin 𝔐'.m.cart Fl.j_pt
  obtain ⟨hext, -, -⟩ := LiePull.main _ _ _ _ 𝔐'.ξ₀ 𝔐'.ξ 𝔐'.f 𝔐'.fn Y.t.G 𝔐'.t.G 𝔐'.m.φ _ _ Fl.M₀ 𝔐'.M
    Fl.j 𝔐'.gen₀ 𝔐'.tie.gen 𝔐'.fn_over 𝔐'.m.cart Y.t.semi.smooth Fl.j_pt
  have hjinj : ∀ x, Fl.j x = 0 → x = 0 := by
    intro x hx
    by_contra hne
    have h1 := hext.2 1 (fun _ => x) (linearIndependent_unique_iff.2 hne)
    exact (linearIndependent_unique_iff.1 h1) hx
  have hV0 : ∀ s, Fl.V₀ s = eigSp ρ₀ (cst₀.comp (labelEmb c s)) := by
    intro s
    ext e
    rw [Fl.V₀_mem]
    simp only [HodgeCpt.Vgen, HodgeCpt.emb, eigSp, Submodule.mem_iInf, LinearMap.mem_ker,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, RingHom.coe_comp, Function.comp_apply]
    refine forall_congr' fun a => ?_
    have h1 : Fl.j (ρ₀ a e - cst₀ (labelEmb c s a) • e) =
        𝔐'.ρ a (Fl.j e) - 𝔐'.cst (labelEmb c s a) • Fl.j e := by
      rw [map_sub, hsemi, map_act 𝔐'.m hact 𝔐'.act Fl.j_pt, ← RingHom.comp_apply 𝔐'.fn cst₀, hcst']
    constructor
    · intro h
      exact hjinj _ (h1.trans h)
    · intro h
      rw [← h1, h, map_zero]
  have hb₀ : ∀ s, LinearIndependent 𝔐'.Ω₀ (b s) ∧
      Submodule.span 𝔐'.Ω₀ (Set.range (b s)) = eigSp ρ₀ (cst₀.comp (labelEmb c s)) :=
    fun s => ⟨(hb s).1, (hb s).2.trans (hV0 s)⟩
  have hmain := lat_core (M₀ := Fl.M₀) (ρ₀ := ρ₀) (cst₀ := cst₀) (b := b) 𝔐' 𝔐'.fn Fl.j 𝔐'.gen₀
    𝔐'.fn_over hs hact Fl.j_pt hb₀
  refine ⟨fun s y₀ => coordSet Fl.M₀ ρ₀ cst₀ b s y₀, hmain.2, hmain.1, ?_⟩
  intro S Ω _ K _ J _ y 𝔐 ψ hd
  obtain ⟨j, hj⟩ := coordLat_lemma_2 𝔐.m Fl.M₀ 𝔐.M hd
  exact ⟨fun s m => j (b s m), lat_core (M₀ := Fl.M₀) (ρ₀ := ρ₀) (cst₀ := cst₀) (b := b) 𝔐 ψ j 𝔐'.gen₀
    hd hs hact hj hb₀⟩
end SheetDecomposition
