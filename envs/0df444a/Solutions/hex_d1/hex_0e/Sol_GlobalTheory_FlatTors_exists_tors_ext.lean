-- Prove2me | solution 1 for GlobalTheory.FlatTors.exists_tors_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T18:05:22.912909+00:00
-- url     : https://prove2.me/submissions/eadbff5b-f54d-48db-9a68-e6875c488619

import Mathlib
import Definitions.hex_e0.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AllTorsMap
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_6e.hex_2c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OverExtOfPoints
import Definitions.hex_19.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionDescentFiniteEtaleCover
import Theorems.hex_ba.hex_4b.Thm_GlobalTheory_FlatTors_TorsExt_exists_ext_local
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a3.hex_71.Thm_GlobalTheory_FiniteFlatKilled_postcomp_apply
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ba.hex_83.Thm_GlobalTheory_HopfQuot_ev_tmul
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_52.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ext_of_schDom
import Theorems.hex_09.hex_e8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_schDom_spec_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FiniteFlatKilled.postcomp_apply
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HopfQuot.ev_tmul
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.FlatTors GlobalTheory.IndefiniteRowSideFullHecke.FlatIsoUnitGenerator
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatTors
open TorsExt
namespace GlobalTheory.FlatTors
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (W : (Sp R).Opens) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (k : ℕ), IsSeparated G.hom → TorsFiniteFlat G W k → ∀ N : Over W.toScheme, FinFlatEt N → Surjective N.hom → ∀ (u : genPart (overW W N) ⟶ G) (d : overW W (N ⊗ N) ⟶ G), u ^ k = 1 → d ^ k = 1 → (∀ (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (a b : TF (R := R) F ⟶ genPart (overW W N)) (c : TF (R := R) F ⟶ overW W (N ⊗ N)), c ≫ (Over.map W.ι).map (fst N N) = a ≫ genι _ → c ≫ (Over.map W.ι).map (snd N N) = b ≫ genι _ → a ≫ u = (b ≫ u) * (c ≫ d)) → ∃ v : overW W N ⟶ G, v ^ k = 1 ∧ genι _ ≫ v = u := by
  intro R _ _ _ _ W G _ _ k hsep hG N hN hs u d hu hd H
  have loc : ∀ x : N.left, ∃ (T : Scheme.{0}) (g : T ⟶ N.left), IsOpenImmersion g ∧ (∃ y, g y = x) ∧
      ∃ (e : (genPart (overW W N)).left ⟶ T) (v : T ⟶ G.left), e ≫ g = (genι _).left ∧
        v ≫ G.hom = g ≫ (overW W N).hom ∧ e ≫ v = u.left := by
    intro x
    let p : PrimeSpectrum R := W.ι (N.hom x)
    have hp : p ∈ W := (N.hom x).2
    obtain ⟨_, ⟨f, rfl⟩, hpf, hfW⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp W.isOpen
    have hf : f ≠ 0 := by
      rintro rfl
      exact hpf p.asIdeal.zero_mem
    have hle : Submonoid.powers f ≤ nonZeroDivisors R := powers_le_nonZeroDivisors_of_noZeroDivisors hf
    let S := Localization.Away f
    have : IsDomain S := IsLocalization.isDomain_localization hle
    have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization S _ hle
    have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers f) S inferInstance
    letI : Algebra S (FractionRing R) := IsLocalization.localizationAlgebraOfSubmonoidLe S (FractionRing R) _ _ hle
    have : IsScalarTower R S (FractionRing R) :=
      IsLocalization.localization_isScalarTower_of_submonoid_le S (FractionRing R) _ _ hle
    have : IsFractionRing S (FractionRing R) :=
      IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers f) S (FractionRing R)
    have hop : IsOpenImmersion (spMap (algebraMap R S)) := IsOpenImmersion.of_isLocalization f
    have hr : Set.range (spMap (algebraMap R S)) = (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum R)) :=
      PrimeSpectrum.localization_away_comap_range S f
    let j : Sp S ⟶ W.toScheme := IsOpenImmersion.lift W.ι (spMap (algebraMap R S)) (by
      rw [hr, Scheme.Opens.range_ι]; exact hfW)
    have hj : j ≫ W.ι = spMap (algebraMap R S) := IsOpenImmersion.lift_fac _ _ _
    have hjo : IsOpenImmersion j := by
      have : IsOpenImmersion (j ≫ W.ι) := by rw [hj]; exact hop
      exact IsOpenImmersion.of_comp j W.ι
    obtain ⟨T, g, q, hg, h⟩ := exists_ext_local hG N hN hs u d hu hd H S j hj
    refine ⟨T, g, MorphismProperty.of_isPullback (P := @IsOpenImmersion) hg.flip hjo, ?_, h⟩
    obtain ⟨s, hs⟩ : p ∈ Set.range (spMap (algebraMap R S)) := by rw [hr]; exact hpf
    have hs' : N.hom x = j s := W.ι.injective (by rw [← Scheme.Hom.comp_apply j, hj]; exact hs.symm)
    obtain ⟨y, hy, -⟩ := Scheme.exists_preimage_of_isPullback hg x s hs'
    exact ⟨y, hy⟩
  choose T g hg hy e v he hv hu' using loc
  have hfl : Flat (overW W N).hom := by
    have := hN.2.1
    change Flat (N.hom ≫ W.ι)
    infer_instance
  have hj : IsSchemeTheoreticallyDominant (jK R) := schDom_spec_map _ (IsFractionRing.injective R _)
  have hdom : IsSchemeTheoreticallyDominant (genι (overW W N)).left :=
    inferInstanceAs (IsSchemeTheoreticallyDominant (pullback.fst (overW W N).hom (jK R)))
  have hqc : QuasiCompact (genι (overW W N)).left :=
    inferInstanceAs (QuasiCompact (pullback.fst (overW W N).hom (jK R)))
  let 𝒰 : N.left.OpenCover := Scheme.Cover.mkOfCovers N.left T g (fun x => ⟨x, hy x⟩) hg
  have hc : ∀ x y, pullback.fst (g x) (g y) ≫ v x = pullback.snd (g x) (g y) ≫ v y := by
    intro x y
    let r : pullback (g x) (g y) ⟶ (overW W N).left := pullback.fst (g x) (g y) ≫ g x
    have : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion (pullback.fst (g x) (g y) ≫ g x))
    refine ext_of_schDom G.hom ?_ (pullback.fst r (genι (overW W N)).left) ?_
    · rw [Category.assoc, Category.assoc, hv, hv, ← Category.assoc, pullback.condition, Category.assoc]
    · have h1 : pullback.fst r (genι (overW W N)).left ≫ pullback.fst (g x) (g y) =
          pullback.snd r (genι (overW W N)).left ≫ e x := by
        rw [← cancel_mono (g x), Category.assoc, Category.assoc, he]
        exact pullback.condition
      have h2 : pullback.fst r (genι (overW W N)).left ≫ pullback.snd (g x) (g y) =
          pullback.snd r (genι (overW W N)).left ≫ e y := by
        rw [← cancel_mono (g y), Category.assoc, Category.assoc, he, ← pullback.condition]
        exact pullback.condition
      rw [← Category.assoc, h1, ← Category.assoc, h2, Category.assoc, Category.assoc, hu', hu']
  let v₀ : N.left ⟶ G.left := 𝒰.glueMorphisms v hc
  have hv₀ : ∀ x, g x ≫ v₀ = v x := fun x => 𝒰.ι_glueMorphisms v hc x
  have hov : v₀ ≫ G.hom = (overW W N).hom := 𝒰.hom_ext _ _ fun x => by
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.hom) (hv₀ x)).trans (hv x))
  let V : overW W N ⟶ G := Over.homMk v₀ hov
  have hV : genι _ ≫ V = u := by
    ext1
    change (genι (overW W N)).left ≫ v₀ = u.left
    by_cases hne : Nonempty N.left
    · obtain ⟨x⟩ := hne
      rw [← he x, Category.assoc, hv₀, hu']
    · have : IsEmpty (genPart (overW W N)).left := ⟨fun y => hne ⟨(genι (overW W N)).left y⟩⟩
      exact (isInitialOfIsEmpty).hom_ext _ _
  refine ⟨V, ?_, hV⟩
  ext1
  refine ext_of_schDom G.hom (by rw [Over.w, Over.w]) (genι (overW W N)).left ?_
  have : genι _ ≫ V ^ k = genι _ ≫ 1 := by
    rw [MonObj.comp_pow, hV, hu]
    simp
  exact congrArg CommaMorphism.left this
end GlobalTheory.FlatTors
