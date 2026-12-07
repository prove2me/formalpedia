-- Prove2me | solution 2 for GlobalTheory.ArcDataDescent.agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T21:36:34.901458+00:00
-- url     : https://prove2.me/submissions/89443dd0-5e4a-4d07-bffb-bfc3532421ca

import Mathlib
import Definitions.hex_60.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDescOfPoints
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsQkPullEquiv
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_85.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsWitOfPull
import Definitions.hex_d2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkDescendsAlongBaseChange
import Definitions.hex_8a.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbedding
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_06.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TauBimultOfIsPullDeg
import Definitions.hex_32.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRingActionOfIsPullDeg
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_7e.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPelUnifPull
import Theorems.hex_b1.hex_64.Thm_GlobalTheory_ArcDataDescent_exists_genericPt
import Theorems.hex_bc.hex_34.Thm_GlobalTheory_ArcDataDescent_exists_match
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_DegPull_exists_isPullDeg
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_f6.hex_6f.Thm_GlobalTheory_MatchRigid_rigid
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_7c.hex_37.Thm_GlobalTheory_TauPull_tauBimult_pull
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_41.hex_dd.Thm_GlobalTheory_exists_oAct_of_isPullDeg
import Theorems.hex_ab.hex_6a.Thm_GlobalTheory_exists_qk_pull_equiv
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ArcDataDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
  {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {W₀ : ValuationSubring ℂ}
  {Y : Model Xo c (c.V W₀).subtype} {O' : Type} [CommRing O'] [IsDomain O'] [CharZero O'] {b : c.V W₀ →+* O'}
  {a : ArcIn D l (c.V W₀).subtype O' b}
  {R V : Type} [CommRing R] [IsDomain R] [CommRing V] [IsDomain V] {I : Ideal R} {I' : Ideal V} {f : O' →+* R} {u : R}
  {χ : Sp R ⟶ Y.X} {t : SAB H (Sp R)} {g : R →+* V}
set_option maxHeartbeats 3200000
namespace GlobalTheory.ArcDataDescent
theorem _root_.solution (hL : Laws) (h2 : Laws2) (h5 : Laws5) (hR : AdmBase R I) (hV : AdmBase V I') (hf : Function.Injective f)
    (hg : Function.Injective g) (y : Sp (FractionRing R) ⟶ Xo.XF c) (hy : y ≫ Y.j = jK R ≫ χ) (m : SABMap t Y.t χ)
    (P : PELUnif I t) (hT : P.TorsionIso) (W : ArcWit Y a I' (g.comp f) (g u) (spMap g ≫ χ))
    (hD : IsPullDeg g P.D.toPre W.P.D.toPre)
    (bc : W.t.G ≅ (Over.pullback (specOf g)).obj t.G) (mbc : IsMonHom bc.hom) (hPU : IsPullUnif g hD bc P.U W.P.U)
    (hm : W.m.φ = (bc.hom.left ≫ pullback.fst t.G.hom (specOf g)) ≫ m.φ)
    (xl : ∀ (x : 𝓞 E) y, hD.xe (x • y) = x • hD.xe y)
    (el : letI := H.starRing; ∀ x, W.P.oD.onB.act x ≫ hD.e.hom =
      hD.e.hom ≫ (Over.pullback (specOf g)).map (P.oD.onB.act x))
    (S : Type) [Field S] (i₁ i₂ : V →+* S) (hi₁ : Function.Injective i₁) (hi₂ : Function.Injective i₂)
    (x₁ x₂ : Sp S ⟶ W.P.D.toPre.P.A.left) (hx₁ : x₁ ≫ W.P.D.toPre.P.A.hom = spMap i₁)
    (hx₂ : x₂ ≫ W.P.D.toPre.P.A.hom = spMap i₂)
    (hx : x₁ ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g) =
      x₂ ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g)) : x₁ ≫ W.φ = x₂ ≫ W.φ := by
  letI := H.starRing
  have gD := pull_grp hD
  have k₀ : ∀ (x : Sp S ⟶ W.P.D.toPre.P.A.left) (i : V →+* S), x ≫ W.P.D.toPre.P.A.hom = spMap i →
      (x ≫ hD.e.hom.left ≫ pullback.fst P.D.toPre.P.A.hom (specOf g)) ≫ P.D.toPre.P.A.hom = spMap (i.comp g) :=
    fun x i e => by rw [Category.assoc, gD.1.w, reassoc_of% e, spMap_comp]
  obtain ⟨h, e₁⟩ : ∃ h : R →+* S, h = i₁.comp g := ⟨_, rfl⟩
  have e₂ : h = i₂.comp g := e₁.trans (congrArg (fun q => q.hom)
    (Spec.map_injective ((k₀ x₁ i₁ hx₁).symm.trans ((congrArg (· ≫ _) hx).trans (k₀ x₂ i₂ hx₂)))))
  have hh : Function.Injective h := by rw [e₁]; exact hi₁.comp hg
  obtain ⟨Wo, hWo, hψ⟩ := h5.psiOnExists R I hR P.D
  have hgen : (specOf h).base (genericPoint (Spec (CommRingCat.of S))) ∈ Wo := by
    have : (specOf h).base (genericPoint (Spec (CommRingCat.of S))) = genericPoint (Spec (CommRingCat.of R)) := by
      rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine]
      exact PrimeSpectrum.ext (Ideal.comap_bot_of_injective h hh)
    rw [this]; exact hWo
  obtain ⟨N, hN, -⟩ := DegPull.exists_isPullDeg hL.polBaseChange R S h P.D.toPre Wo hψ hgen
  obtain ⟨modN, oN, xlN, elN⟩ := exists_oAct_of_isPullDeg hL.globalFns R S h P.D.toPre N hN (𝓞 E) P.oD
  have bN := TauPull.tauBimult_pull hL.globalFns hN P.D.tau_bimult
  let xD : W.P.D.toPre.X ≃ₗ[𝓞 E] P.D.toPre.X := { hD.xe with map_smul' := xl }
  let xN : N.X ≃ₗ[𝓞 E] P.D.toPre.X := { hN.xe with map_smul' := xlN }
  let e : a.D₀.X ≃ₗ[𝓞 E] N.X := (W.e.trans xD).trans xN.symm
  have hxe : ∀ y, hN.xe (e y) = hD.xe (W.e y) := fun y => xN.apply_symm_apply _
  obtain ⟨r₁, he₁, w₁, a₁, b₁, M₁, L₁⟩ := exists_match hL h2 hR hV hg m P W hD bc mbc hPU hm el N oN hN elN e hxe i₁ hi₁ e₁
  obtain ⟨r₂, he₂, w₂, a₂, b₂, M₂, L₂⟩ := exists_match hL h2 hR hV hg m P W hD bc mbc hPU hm el N oN hN elN e hxe i₂ hi₂ e₂
  obtain ⟨hφ, -, -⟩ := MatchRigid.rigid hL h2 E H D l c W₀ O' b a S (h.comp f) (h u) (hh.comp hf) N oN _ _ he₁ he₂ w₁ w₂ e e
    bN M₁ M₂ (fun _ => rfl) (fun F _ _ _ _ uF ha hu v hv q₀ q₁ q₂ hq₀ hy₁ hy₂ hg₁ hg₂ => by
      let ga : FractionRing R →+* F := IsFractionRing.lift
        (g := (algebraMap (FractionRing S) F).comp ((algebraMap S (FractionRing S)).comp h))
        ((algebraMap (FractionRing S) F).injective.comp ((IsFractionRing.injective S _).comp hh))
      letI := ga.toAlgebra
      have hF : ∀ x : R, algebraMap (FractionRing R) F (algebraMap R (FractionRing R) x) =
          algebraMap (FractionRing S) F (algebraMap S (FractionRing S) (h x)) := fun x =>
        IsFractionRing.lift_algebraMap _ x
      obtain ⟨τ, hτ, hτ', -⟩ := exists_qk_pull_equiv hL h2 R S h P.D.toPre N hN P.D.tau_bimult bN F hF l.M
      obtain ⟨p₁, rfl⟩ := τ.surjective q₁
      obtain ⟨p₂, rfl⟩ := τ.surjective q₂
      have hyF : (jFK (R := R) F ≫ y) ≫ Y.j = jFK (R := R) F ≫ jK R ≫ χ := by rw [Category.assoc, hy]
      have hσw : (Y.oF.eta v).left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w (Y.oF.eta v)
      have hmw : Y.m.φ ≫ Y.t.G.hom = Y.oF.t.G.hom ≫ Y.jQ ≫ pullback.fst _ _ := Y.m.cart.1.w
      have hc0 : ((jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ) ≫ Y.t.G.hom = (jFK (R := R) F ≫ jK R) ≫ χ := by
        simp only [Category.assoc]
        rw [hmw, reassoc_of% hσw]
        simpa only [Category.assoc, Model.j] using hyF
      obtain ⟨x, hx⟩ := exists_genericPt P (m.cart.1.lift _ _ hc0) (m.cart.1.lift_snd _ _ hc0)
      have hx' : x.left ≫ P.U.gen.inv.left ≫ pullback.fst t.G.hom (jK R) ≫ m.φ =
          (jFK (R := R) F ≫ y) ≫ (Y.oF.eta v).left ≫ Y.m.φ := by
        rw [reassoc_of% hx]; exact m.cart.1.lift_fst _ _ hc0
      have A₁ := L₁ F hF uF (fun x => (ha x).trans (hF _).symm) (hu.trans (hF _).symm) _ hyF v hv q₀ p₁ _ x hq₀
        ((hτ p₁ _).1 rfl).1 ((hτ p₁ _).1 rfl).2 hy₁ hg₁ hx'
      have A₂ := L₂ F hF uF (fun x => (ha x).trans (hF _).symm) (hu.trans (hF _).symm) _ hyF v hv q₀ p₂ _ x hq₀
        ((hτ p₂ _).1 rfl).1 ((hτ p₂ _).1 rfl).2 hy₂ hg₂ hx'
      obtain ⟨fn, f₁, -, f₂, -⟩ := hT F l.M (le_trans (by norm_num) l.three_le)
      exact (hτ' p₁ p₂).1 ((f₂ p₁ p₂).1 (((f₁ p₁ x).1 A₁).symm.trans ((f₁ p₂ x).1 A₂))))
  have gN := pull_grp hN
  have w₀ := (k₀ x₁ i₁ hx₁).trans ((congrArg spMap e₁.symm).trans (Category.id_comp _).symm)
  have z₁ := gN.1.lift_fst _ _ w₀
  have z₂ := gN.1.lift_snd _ _ w₀
  have c₁ : gN.1.lift _ _ w₀ ≫ r₁ = x₁ := gD.1.hom_ext (by rw [Category.assoc, b₁, z₁])
    (by rw [Category.assoc, a₁, reassoc_of% z₂, hx₁])
  have c₂ : gN.1.lift _ _ w₀ ≫ r₂ = x₂ := gD.1.hom_ext (by rw [Category.assoc, b₂, z₁, hx])
    (by rw [Category.assoc, a₂, reassoc_of% z₂, hx₂])
  rw [← c₁, Category.assoc, hφ, ← Category.assoc, c₂]
end GlobalTheory.ArcDataDescent
