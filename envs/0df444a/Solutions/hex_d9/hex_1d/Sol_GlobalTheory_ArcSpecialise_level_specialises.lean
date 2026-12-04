-- Prove2me | solution 1 for GlobalTheory.ArcSpecialise.level_specialises
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:20:16.282848+00:00
-- url     : https://prove2.me/submissions/f08b0539-a56c-4421-bfed-39a28ffa6434

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_4d.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifPowOf3
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_f6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SmoothOfRelativeDimensionOfGeneric
import Definitions.hex_16.hex_66.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_DvrAdmissibleBaseAndPowerSeriesEvalUniformiser
import Definitions.hex_8a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcWitPsiOnBasicOpen
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUSpecialises
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ArcDataSpecialiseAtUniformiser
import Theorems.hex_df.hex_f3.Thm_GlobalTheory_ArcSpecialise_qkExt_trans
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_18.hex_3e.Thm_GlobalTheory_ArcSpecialise_dvd_be
import Theorems.hex_cc.hex_29.Thm_GlobalTheory_ArcSpecialise_exists_gtPt
import Theorems.hex_39.hex_52.Thm_GlobalTheory_ArcSpecialise_exists_lift_open
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_ArcSpecialise_exists_partner
import Theorems.hex_5f.hex_3c.Thm_GlobalTheory_ArcSpecialise_gm_unitOn_spMap
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_ArcSpecialise_isPullF_of_genRel
import Theorems.hex_0a.hex_ce.Thm_GlobalTheory_ArcSpecialise_pmaps_of_genRel
import Theorems.hex_0d.hex_47.Thm_GlobalTheory_ArcTransport_dvd_be
import Theorems.hex_b4.hex_17.Thm_GlobalTheory_Cartier_SecMaps_isGen
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_1b.hex_0d.Thm_GlobalTheory_qkToAkU_specialises
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_90.hex_9d.Thm_P2M_GlobalTheory_ArcSpecialise_gt_T_push_ac63eb46f3fe
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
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
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ArcSpecialise
open NumberField ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull (om)
open GlobalTheory.ArcTransport (unitStk GtRel)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}
  {O' : Type} [CommRing O'] [IsDomain O'] {b : O →+* O'} {a : ArcIn D l β O' b} {R R' : Type} [CommRing R]
  [IsDomain R] [CommRing R'] [IsDomain R'] {I : Ideal R} {I' : Ideal R'} {f : O' →+* R} {u : R} {χ : Sp R ⟶ Y.X}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ArcSpecialise
theorem _root_.solution (hL : Laws) (hL₂ : Laws2) (hT : TwistBaseChangeStatement) (hR : AdmBase R I)
    (hR' : AdmBase R' I') (W : ArcWit Y a I f u χ) (hχ : χ ≫ Y.s = spMap f ≫ spMap b) {g : R →+* R'}
    {G' : Over (Sp R')} [GrpObj G'] [IsCommMonObj G'] {bc : G' ≅ (Over.pullback (specOf g)).obj W.t.G}
    (mbc : IsMonHom bc.hom) {A' : PolAV (Sp (FractionRing R'))} {D' : DegData R' I'}
    {hD : IsPullDeg g W.P.D.toPre D'.toPre} {U' : Unif I' D' A' G'} (hPU : IsPullUnif g hD bc W.P.U U')
    {w' : LB.Iso D'.toPre.P.L (a.D₀.P.L.pull (PsiEvenPull.proj hD ≫ W.φ))} (T : Tri W.w hD.w w')
    {F' : Type} [Field F'] [Algebra (FractionRing R') F'] [Algebra (FractionRing O') F'] (σ : R →+* PowerSeries F')
    (hσ : Function.Injective σ)
    (h₁ : ∀ x, σ (f x) = PowerSeries.C (algebraMap (FractionRing O') F' (algebraMap O' _ x)))
    (h₂ : ∀ r, PowerSeries.constantCoeff (σ r) = algebraMap (FractionRing R') F' (algebraMap R' _ (g r)))
    {uF : F'} (huF : uF = algebraMap (FractionRing R') F' (algebraMap R' _ (g u))) (h0 : uF ≠ 0)
    (yF : Sp F' ⟶ Xo.XF c) (hyF : yF ≫ Y.j = jFK (R := R') F' ≫ jK R' ≫ spMap g ≫ χ)
    (k : ℕ) (p₀ : QkPt a.D₀ (FractionRing O') k) (s : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G)
    (hs : (k = l.A ∧ ∃ v, HEq p₀ (a.etaA v) ∧ s = Y.oF.etaA v) ∨
      (k = l.M ∧ ∃ v ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) D.La),
        HEq p₀ (a.eta v) ∧ s = Y.oF.eta v))
    (q₀ : QkPt a.D₀ F' k) (q : QkPt D'.toPre F' k) (x : TFK (R := R') F' ⟶ A'.A)
    (e₁ : QkExt (algebraMap _ F') p₀ q₀) (e₂ : hD.xe q.y = W.e q₀.y)
    (e₃ : ∀ z z', hD.xe z' = W.e z → GenRel w' (q.g.s z') (q₀.g.s z) (uF ^ (a.be q₀.y z / k)))
    (e₄ : x.left ≫ U'.gen.inv.left ≫ pullback.fst G'.hom (jK R') ≫ bc.hom.left ≫
      pullback.fst W.t.G.hom (specOf g) ≫ W.m.φ = yF ≫ s.left ≫ Y.m.φ) :
    QkToAkU U'.toUnifPre F' k q x := by
  obtain ⟨s1, s2, -, -, s5, s6⟩ := W.spec
  have hk : 1 ≤ k := by
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact l.A_pos
    · exact le_trans (by norm_num) l.three_le
  have hkM : k ∣ l.M' := by
    rcases hs with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact Nat.dvd_lcm_right _ _
    · exact Nat.dvd_lcm_left _ _
  obtain ⟨π, hπ⟩ : ∃ π : PowerSeries F' →+* F', π = PowerSeries.constantCoeff := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : F' →+* PowerSeries F', κ = PowerSeries.C := ⟨_, rfl⟩
  rw [← hκ] at h₁
  rw [← hπ] at h₂
  have πκ : ∀ t, π (κ t) = t := fun t => by rw [hπ, hκ]; exact PowerSeries.constantCoeff_C t
  have loc : IsLocalHom π := ⟨fun t ht => by rw [hπ] at ht; exact PowerSeries.isUnit_iff_constantCoeff.2 ht⟩
  obtain ⟨F, _, _, ιF, hιF⟩ : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (ιF : PowerSeries F' →+* F),
      Function.Injective ιF :=
    ⟨AlgebraicClosure (FractionRing (PowerSeries F')), inferInstance, inferInstance,
      (algebraMap (FractionRing (PowerSeries F')) _).comp (algebraMap (PowerSeries F') _),
      (algebraMap (FractionRing (PowerSeries F')) (AlgebraicClosure (FractionRing (PowerSeries F')))).injective.comp
        (IsFractionRing.injective (PowerSeries F') (FractionRing (PowerSeries F')))⟩
  letI : Algebra (FractionRing R) F := (IsFractionRing.lift (g := ιF.comp σ) (hιF.comp hσ)).toAlgebra
  letI : Algebra (FractionRing O') F := ((ιF.comp κ).comp (algebraMap (FractionRing O') F')).toAlgebra
  have hRF : ∀ r, algebraMap (FractionRing R) F (algebraMap R _ r) = ιF (σ r) := fun r =>
    IsFractionRing.lift_algebraMap _ r
  have hF : ∀ x, algebraMap (FractionRing O') F (algebraMap O' _ x) =
      algebraMap (FractionRing R) F (algebraMap R _ (f x)) := fun x => by rw [hRF, h₁]; rfl
  have hρ : spMap ιF ≫ spMap σ = jFK (R := R) F ≫ jK R :=
    (spMap_comp _ _).symm.trans ((congrArg spMap (RingHom.ext fun r => (hRF r).symm)).trans (spMap_comp _ _))
  have hπσ : spMap π ≫ spMap σ = jFK (R := R') F' ≫ jK R' ≫ spMap g :=
    (spMap_comp _ _).symm.trans ((congrArg spMap (RingHom.ext h₂)).trans ((spMap_comp _ _).trans
      (congrArg (jFK (R := R') F' ≫ ·) (spMap_comp g _))))
  have hπκ : spMap π ≫ spMap κ = 𝟙 _ :=
    (spMap_comp _ _).symm.trans ((congrArg spMap (RingHom.ext πκ : _ = RingHom.id F')).trans (Spec.map_id _))
  have hσf : spMap σ ≫ spMap f = spMap κ ≫ jFK (R := O') F' ≫ jK O' :=
    (spMap_comp _ _).symm.trans ((congrArg spMap (RingHom.ext h₁)).trans ((spMap_comp _ _).trans
      (congrArg (spMap κ ≫ ·) (spMap_comp _ _))))
  let ρ : TF (R := R) F ⟶ Over.mk (specOf σ) := Over.homMk (spMap ιF) hρ

  obtain ⟨yS, y₁, y₂⟩ := exists_lift_open π κ hπκ (spMap σ ≫ χ) yF
    (by rw [hyF, reassoc_of% hπσ]) (by
      rw [Category.assoc, hχ, reassoc_of% hσf, reassoc_of% hπκ])
  have sw : s.left ≫ Y.m.φ ≫ Y.t.G.hom = Y.j := by
    have e : Y.m.φ ≫ Y.t.G.hom = Y.oF.t.G.hom ≫ Y.j := Y.m.cart.1.w
    have e' : s.left ≫ Y.oF.t.G.hom = 𝟙 _ := Over.w s
    rw [e, ← Category.assoc, e', Category.id_comp]
  obtain ⟨xS, hxS⟩ : ∃ xS : Over.mk (specOf σ) ⟶ W.t.G, xS.left ≫ W.m.φ = yS ≫ s.left ≫ Y.m.φ :=
    ⟨Over.homMk (W.m.cart.1.lift (yS ≫ s.left ≫ Y.m.φ) (spMap σ) (by
      rw [Category.assoc, Category.assoc, sw, y₁])) (W.m.cart.1.lift_snd _ _ _), W.m.cart.1.lift_fst _ _ _⟩
  have xw : xS.left ≫ W.t.G.hom = spMap σ := Over.w xS
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : TFK (R := R) F ⟶ W.P.A.A,
      x₀.left ≫ W.P.U.gen.inv.left ≫ pullback.fst W.t.G.hom (jK R) = ρ.left ≫ xS.left := by
    let z : TFK (R := R) F ⟶ (Over.pullback (jK R)).obj W.t.G :=
      Over.homMk (pullback.lift (ρ.left ≫ xS.left) (jFK (R := R) F) (Over.w (ρ ≫ xS))) (pullback.lift_snd _ _ _)
    refine ⟨z ≫ W.P.U.gen.hom, ?_⟩
    have hgi : W.P.U.gen.hom.left ≫ W.P.U.gen.inv.left = 𝟙 _ := by
      rw [← Over.comp_left, Iso.hom_inv_id, Over.id_left]
    show (z.left ≫ W.P.U.gen.hom.left) ≫ _ = _
    rw [Category.assoc, ← Category.assoc W.P.U.gen.hom.left, hgi, Category.id_comp]
    exact pullback.lift_fst _ _ _
  have hx : x.left ≫ U'.gen.inv.left ≫ pullback.fst G'.hom (jK R') ≫ bc.hom.left ≫
      pullback.fst W.t.G.hom (specOf g) = specOf π ≫ xS.left := by
    apply W.m.cart.1.hom_ext
    · refine Eq.trans ?_ (e₄.trans ?_)
      · simp only [Category.assoc]
      · rw [← y₂, Category.assoc, ← hxS, Category.assoc]
    · have a1 : bc.hom.left ≫ pullback.snd W.t.G.hom (specOf g) = G'.hom := Over.w bc.hom
      have a2 : U'.gen.inv.left ≫ pullback.snd G'.hom (jK R') = A'.A.hom := Over.w U'.gen.inv
      have a3 : x.left ≫ A'.A.hom = jFK (R := R') F' := Over.w x
      rw [Category.assoc (specOf π), xw, hπσ]
      simp only [Category.assoc, pullback.condition, pullback.condition_assoc, reassoc_of% a1, reassoc_of% a2,
        reassoc_of% a3]

  obtain ⟨uS, huS⟩ : IsUnit (σ u) := loc.1 _ (by rw [h₂, ← huF]; exact h0.isUnit)
  obtain ⟨q₁, hq₁, -⟩ := TorusExt.existsUnique_qkExt a.bimult (ιF.comp κ) rfl q₀
  have hv : ((Units.map ιF.toMonoidHom uS : Fˣ) : F) = algebraMap (FractionRing R) F (algebraMap R _ u) := by
    rw [hRF, ← huS]; rfl
  obtain ⟨p₁, hp₁, hp₁'⟩ := exists_partner hL.globalFns W (Units.map ιF.toMonoidHom uS) hF hv hkM q₁
  obtain ⟨gp, gb, gv⟩ := exists_gtPt hL.globalFns s1 s2 (e := W.e.toAddEquiv) s5 q₀.g (Over.mk (specOf σ)) (spMap κ) hσf
    (fun z => unitOn (uS ^ (a.be q₀.y z / k))) (fun y z => by
      rw [map_add, Int.add_ediv_of_dvd_left (dvd_be a hkM _ _), zpow_add]
      exact map_mul (Units.map _) _ _)
  have pull : GtPt.IsPullF F ρ.left gp p₁.g := by
    obtain ⟨c₁, c₂, c₃⟩ := hq₁
    rw [spMap_comp] at c₂ c₃
    exact isPullF_of_genRel s1 s2 gb gv (spMap ιF) hρ c₂ c₃ (fun z y => by
      rw [c₁, ← map_zpow]
      exact gm_unitOn_spMap ιF _ y) hp₁'
  have toA : QkToAkU W.P.U.toUnifPre F k p₁ x₀ :=
    (s6 F _ hF hv).2 (spMap ιF ≫ yS) (by rw [Category.assoc, y₁, reassoc_of% hρ]) k p₀ s hs q₁ p₁ x₀
      (qkExt_trans e₁ hq₁) hp₁ (fun z => by
        have := hp₁' z
        rw [Units.val_zpow_eq_zpow_val] at this
        exact this) (by
        refine Eq.trans ?_ ((congrArg (· ≫ W.m.φ) hx₀).trans ?_)
        · simp only [Category.assoc]
        · rw [Category.assoc, hxS, Category.assoc]; rfl)

  have gD := pull_grp hD
  have hb : q.g.b.left ≫ PsiEvenPull.proj hD = specOf π ≫ gp.b.left := by
    apply s1.1.hom_ext
    · have b₀ : q.g.b.left ≫ PsiEvenPull.proj hD ≫ W.φ = q₀.g.b.left := (e₃ 0 0 (by rw [map_zero, map_zero])).1 2
      refine (Category.assoc _ _ _).trans (b₀.trans (Eq.symm ((Category.assoc _ _ _).trans ?_)))
      exact (congrArg (spMap π ≫ ·) gb).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ q₀.g.b.left) hπκ).trans (Category.id_comp _)))
    · have b₁ : q.g.b.left ≫ D'.toPre.P.A.hom = jFK (R := R') F' ≫ jK R' := Over.w q.g.b
      have b₂ : gp.b.left ≫ W.P.D.toPre.P.A.hom = spMap σ := Over.w gp.b
      refine (Category.assoc _ _ _).trans ((congrArg (q.g.b.left ≫ ·) gD.1.w).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ spMap g) b₁).trans ((Category.assoc _ _ _).trans (hπσ.symm.trans ?_)))))
      exact ((Category.assoc _ _ _).trans (congrArg (spMap π ≫ ·) b₂)).symm
  refine _root_.GlobalTheory.qkToAkU_specialises hL hL₂ hT R R' I I' hR hR' g W.P.D W.P.A W.t.G W.P.U G' bc mbc A' D' hD U' hPU W.t.semi
    (PowerSeries F') σ F ιF hιF ρ rfl F' π loc h₂ k hk gp p₁ q pull ?_ hb (fun z' => ?_) xS x₀ x hx₀ hx toA
  · rw [hp₁, hq₁.1, ← e₂, AddEquiv.symm_apply_apply]
  · obtain ⟨z, hz⟩ := W.e.surjective (hD.xe z')
    have hπu : ((Units.map π.toMonoidHom (uS ^ (a.be q₀.y z / k)) : F'ˣ) : F') = uF ^ (a.be q₀.y z / k) := by
      rw [map_zpow, Units.val_zpow_eq_zpow_val, huF, ← h₂, ← huS]; rfl
    refine pmaps_of_genRel T ((isGen_iff _).1 s2) ((isGen_iff _).1 hD.w_gen) a.D₀.P.isLB W.P.D.toPre.P.isLB
      D'.toPre.P.isLB (gp.isGen _) (q₀.g.isGen z) (q.g.isGen z') (spMap π)
      (gtφT_push gD (hD.c_pr z') (T := Over.mk (specOf σ)) (T' := TF (R := R') F') (spMap π) hb)
      (Units.map π.toMonoidHom (uS ^ (a.be q₀.y z / k))) (fun y J J' hJ hJ' => ?_) (hπu ▸ e₃ z z' hz.symm)
    exact (congrArg₂ (· * ·) (gm_unitOn_spMap π _ y).symm
      (congrArg (fun r => val (q₀.g.s z) r y J) hπκ.symm)).trans (gv z _ hz _ (spMap π) y J J' hJ hJ')
end GlobalTheory.ArcSpecialise
