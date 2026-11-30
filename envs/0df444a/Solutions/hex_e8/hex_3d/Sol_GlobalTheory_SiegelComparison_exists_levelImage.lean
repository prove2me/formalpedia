-- Prove2me | solution 1 for GlobalTheory.SiegelComparison.exists_levelImage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:22:27.03014+00:00
-- url     : https://prove2.me/submissions/ac99963b-670b-49e0-8881-d81e44d267ae

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_99.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocal
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_fd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GenericPartDenseProOpen
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_17.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleLatticeTorsionHom
import Definitions.hex_25.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GoodPullback
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_5f.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EtaleOfSemilocalDedekindOfBirational
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_MonoOfUnramifiedOfPoints
import Definitions.hex_03.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsClosedImmersionRestrict
import Definitions.hex_ee.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianLocusFiniteEtale
import Definitions.hex_e2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteLiftRestrict
import Definitions.hex_fd.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelDataPullbackOfLevelMap
import Definitions.hex_e6.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelsSiegelFamilyComparison
import Theorems.hex_e2.hex_e2.Thm_GlobalTheory_SiegelComparison_exists_pull
import Theorems.hex_14.hex_1f.Thm_GlobalTheory_SiegelComparison_exists_section
import Theorems.hex_bf.hex_11.Thm_GlobalTheory_SiegelComparison_exists_cancel
import Theorems.hex_3b.hex_87.Thm_GlobalTheory_SiegelComparison_isAbelianScheme_of_proper
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_SiegelComparison_exists_genericPart
import Theorems.hex_3b.hex_8f.Thm_GlobalTheory_SiegelComparison_levels_pow
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_CommPairing_exists_pull
import Theorems.hex_08.hex_b3.Thm_GlobalTheory_DenseFibreIso_main
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_FiniteImage_main
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_UU_exists_pull
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_63.hex_fc.Thm_GlobalTheory_existsUnique_lift_of_densePart
import Theorems.hex_19.hex_f7.Thm_GlobalTheory_exists_finiteEtale_latticeTorsionHom
import Theorems.hex_dd.hex_6a.Thm_GlobalTheory_moduli_isClosedImmersion
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_of_proper
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_cancel
import Theorems.hex_76.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pullCubComp
import Theorems.hex_6d.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabComp
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.SiegelComparison
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.SiegelComparison
theorem _root_.solution (L₁ : Out.Laws) (L₂ : Out.Laws2) (L₃ : Out.Laws3) [Module.Free ℤ D.La] [Module.Finite ℤ D.La]
    (Y : Model Xo c β) (hβ : IsDedFrac β) (U : Y.X.Opens) (hU : (U : Set Y.X) = abLocus Y.t.G)
    (hn : IsUnit ((l.M * l.A : ℕ) : O)) {T : Scheme.{0}} (sT : T ⟶ Sp O) [LocallyOfFiniteType sT] [QuasiCompact sT]
    (tT : SAB H T) (hT : IsProper tT.G.hom) (f : U.toScheme ⟶ T) [IsFinite f] (hf : f ≫ sT = U.ι ≫ Y.s)
    (tU : SAB H U.toScheme) (m₁ : SABMap tU Y.t U.ι) (m₂ : SABMap tU tT f) :
    ∃ (XX : Scheme.{0}) (u : U.toScheme ⟶ XX) (i : XX ⟶ T) (W : XX.Opens) (t : SAB H XX) (m : SABMap tU t u)
      (η' ηA' : D.La → (𝟙_ (Over XX) ⟶ t.G)),
      u ≫ i = f ∧ IsFinite u ∧ Surjective u ∧ Dense (W : Set XX) ∧ IsIso (u ∣_ W) ∧
      Dense ((u ⁻¹ᵁ W : U.toScheme.Opens) : Set U.toScheme) ∧
      IsAbelianScheme t.G ∧ IsReduced XX ∧ Flat (i ≫ sT) ∧ IsFinite i ∧ FormallyUnramified i ∧
      ∀ (a : D.La) (j' : Xo.XF c ⟶ U.toScheme) (g₁ : Xo.XF c ⟶ tU.G.left), j' ≫ U.ι = Y.j →
        (g₁ ≫ m₁.φ = (Y.oF.eta a).left ≫ Y.m.φ → g₁ ≫ m.φ = j' ≫ u ≫ (η' a).left) ∧
        (g₁ ≫ m₁.φ = (Y.oF.etaA a).left ≫ Y.m.φ → g₁ ≫ m.φ = j' ≫ u ≫ (ηA' a).left) := by
  obtain ⟨j, hj, pb, hN, hnorm, j₁, j₂, j₃, j₄⟩ := exists_genericPart Y hβ U hU
  obtain ⟨⟨_, hD⟩, _, hF⟩ := hβ
  letI : Algebra O c.F := β.toAlgebra
  have hn' : IsUnit ((l.M * l.A : ℕ) : Γ(T, ⊤)) := by
    simpa using hn.map (sT.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of O)).inv.hom)
  obtain ⟨Z, et, z₁, z₂, -, -, hZ⟩ := exists_finiteEtale_latticeTorsionHom T tT.G (l.M * l.A) (D.La × D.La)
    (isAbelianScheme_of_proper tT hT) hn'
  obtain ⟨ν₀, hν₀⟩ := exists_cancel m₁ Y.m j hj
  obtain ⟨ν₁, hν₁⟩ := sabComp pullCubComp E H _ _ _ tT tU Y.oF.t f j m₂ ν₀
  obtain ⟨h, hh, -⟩ := hZ _ (fun x => pushHom ν₁.cart _ (Y.oF.eta x.1 * Y.oF.etaA x.2))
    (fun x y => by
      rw [← map_mul, Prod.fst_add, Prod.snd_add, Y.oF.eta_add, Y.oF.etaA_add, _root_.mul_mul_mul_comm])
    (fun x => by rw [← map_pow, levels_pow, map_one])
  have e₀ : Y.oF.eta 0 = 1 := Y.oF.eta_ker 0 (Submodule.zero_mem _)
  have e₀' : Y.oF.etaA 0 = 1 := by simpa using Y.oF.etaA_ker 0
  obtain ⟨k, hk⟩ : ∃ k : Xo.XF c ⟶ Z.left, k = h.left := ⟨_, rfl⟩
  have hw : k ≫ Z.hom = j ≫ f := by rw [hk]; exact (Over.w h).trans (Category.id_comp _)
  have k₁ : ∀ a, k ≫ (et (a, 0)).left = (Y.oF.eta a).left ≫ ν₁.φ := fun a => by
    have := congrArg (fun z => z.left) (hh (a, 0))
    rw [hk]
    simp only [e₀', _root_.mul_one] at this
    exact this
  have k₂ : ∀ a, k ≫ (et (0, a)).left = (Y.oF.etaA a).left ≫ ν₁.φ := fun a => by
    have := congrArg (fun z => z.left) (hh (0, a))
    rw [hk]
    simp only [e₀, _root_.one_mul] at this
    exact this
  obtain ⟨u₀, ⟨hu₁, hu₂⟩, -⟩ := existsUnique_lift_of_densePart _ _ _ _ j hnorm j₁ j₂ j₃ j₄ Z.hom f k inferInstance hw
  have hu₀ : IsFinite u₀ := by
    have : IsFinite (u₀ ≫ Z.hom) := by rw [hu₂]; infer_instance
    exact IsFinite.of_comp _ Z.hom
  have hs : u₀ ≫ Z.hom ≫ sT = U.ι ≫ Y.s := by rw [reassoc_of% hu₂, hf]

  let p : pullback (Z.hom ≫ sT) (spMap β) ⟶ Z.left := pullback.fst _ _
  let g : Xo.XF c ⟶ pullback (Z.hom ≫ sT) (spMap β) :=
    pullback.lift k (pullback.snd _ _) (by rw [← hu₁, Category.assoc, hs, pb.w])
  have hg₁ : g ≫ p = k := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have pb' : IsPullback j g u₀ p :=
    IsPullback.of_bot (by rw [hs, hg₂]; exact pb) (by rw [hu₁, hg₁]) (IsPullback.of_hasPullback _ _)
  obtain ⟨tF, ⟨mF⟩⟩ := exists_pull L₃.cubePull (p ≫ Z.hom) tT
  obtain ⟨νF, hνF⟩ := exists_cancel mF ν₁ g (by rw [reassoc_of% hg₁, hw])
  choose σ hσ using fun x => exists_section mF (p ≫ (et x).left) (by rw [Category.assoc, Over.w])
  have key : ∀ {X : Scheme.{0}} {q : X ⟶ Z.left} {t : SAB H X} (mX : SABMap t tT (q ≫ Z.hom)) (r : Xo.XF c ⟶ X)
      (y : Xo.XF c ⟶ t.G.left) (x : D.La × D.La) (τ : 𝟙_ (Over X) ⟶ t.G) (e : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G),
      r ≫ q = k → τ.left ≫ mX.φ = q ≫ (et x).left → k ≫ (et x).left = e.left ≫ ν₁.φ →
      y ≫ mX.φ = e.left ≫ ν₁.φ → y ≫ t.G.hom = r → y = r ≫ τ.left := by
    intro X q t mX r y x τ e a₁ a₂ a₃ a₄ a₅
    apply mX.cart.1.hom_ext
    · rw [Category.assoc]
      erw [a₂]
      rw [reassoc_of% a₁, a₃, a₄]
    · rw [a₅, Category.assoc]
      erw [Over.w τ]
      exact (Category.comp_id _).symm
  have hsec : ∀ {X : Scheme.{0}} {t : SAB H X} {r : Xo.XF c ⟶ X} (ν : SABMap Y.oF.t t r)
      (e : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G), (e.left ≫ ν.φ) ≫ t.G.hom = r := by
    intro X t r ν e
    rw [Category.assoc, ν.cart.1.w, ← Category.assoc, Over.w e]
    exact Category.id_comp _
  have hcl : IsClosedImmersion g := moduli_isClosedImmersion L₁ L₂ L₃ E H D l Xo c Y.oF Y.m0 _ (pullback.snd _ _) tF g νF
    (fun a => σ (a, 0)) (fun a => σ (0, a)) hg₂
    (fun a => key mF g _ _ _ _ hg₁ (hσ _) (k₁ a) (by rw [← hνF]; exact Category.assoc _ _ _) (hsec νF _))
    (fun a => key mF g _ _ _ _ hg₁ (hσ _) (k₂ a) (by rw [← hνF]; exact Category.assoc _ _ _) (hsec νF _))
    (MorphismProperty.of_isPullback (P := @IsFinite) pb' hu₀)
  have hred : IsReduced U.toScheme := by
    have : ∀ x : U.toScheme, _root_.IsReduced (U.toScheme.presheaf.stalk x) := fun x => by
      obtain ⟨_, _⟩ := hnorm x
      infer_instance
    exact isReduced_of_isReduced_stalk _
  have := Y.flat
  obtain ⟨XX, u, i, W, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := FiniteImage.main O c.F _ _ u₀ (Z.hom ≫ sT) hu₀ hred
    (by rw [hs]; infer_instance) inferInstance inferInstance (by
      have e : pb'.isoPullback.inv ≫ g = pullback.snd u₀ p := pb'.isoPullback_inv_snd
      change IsClosedImmersion (pullback.snd u₀ p)
      rw [← e]; infer_instance)
  obtain ⟨t, ⟨mt⟩⟩ := exists_pull L₃.cubePull (i ≫ Z.hom) tT
  obtain ⟨m, hm⟩ := exists_cancel mt m₂ u (by rw [reassoc_of% a₁, hu₂])
  choose τ hτ using fun x => exists_section mt (i ≫ (et x).left) (by rw [Category.assoc, Over.w])
  refine ⟨XX, u, i ≫ Z.hom, W, t, m, fun a => τ (a, 0), fun a => τ (0, a), by rw [reassoc_of% a₁, hu₂], a₃, a₄, a₅,
    a₆, a₇, isAbelianScheme_of_proper t (MorphismProperty.of_isPullback (P := @IsProper) mt.cart.1 hT), a₈,
    by rw [Category.assoc]; exact a₉, inferInstance,
    MorphismProperty.comp_mem @FormallyUnramified _ _ inferInstance inferInstance, fun a j' g₁ hj' => ?_⟩
  obtain rfl : j' = j := by rw [← cancel_mono U.ι, hj, hj']
  have : Mono m₁.φ := MorphismProperty.of_isPullback (P := .monomorphisms _) m₁.cart.1.flip
    (inferInstanceAs (Mono U.ι))
  have fin : ∀ (x : D.La × D.La) (e : 𝟙_ (Over (Xo.XF c)) ⟶ Y.oF.t.G), k ≫ (et x).left = e.left ≫ ν₁.φ →
      g₁ ≫ m₁.φ = e.left ≫ Y.m.φ → g₁ ≫ m.φ = j' ≫ u ≫ (τ x).left := by
    intro x e b₁ b₂
    have b₃ : g₁ = e.left ≫ ν₀.φ := by
      rw [← cancel_mono m₁.φ, b₂, ← hν₀]; exact (Category.assoc _ _ _).symm
    refine (key mt (j' ≫ u) _ x _ e (by rw [Category.assoc, a₁, hu₁]) (hτ x) b₁ ?_ ?_).trans (Category.assoc _ _ _)
    · rw [Category.assoc, hm, hν₁, b₃]; exact Category.assoc _ _ _
    · rw [Category.assoc, m.cart.1.w, ← Category.assoc, b₃]
      exact congrArg (· ≫ u) (hsec ν₀ e)
  exact ⟨fin _ _ (k₁ a), fin _ _ (k₂ a)⟩
end GlobalTheory.SiegelComparison
