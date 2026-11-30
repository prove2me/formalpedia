-- Prove2me | solution 1 for PositivityTheory.Xgf.BaseChangeTangents.bcTan_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:37:58.13885+00:00
-- url     : https://prove2.me/submissions/5c6cb8b0-f17e-4792-a97d-23f54ee8149b

import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_44.hex_f4.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_SpMapMonoOfFraction
import Theorems.hex_15.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_dualMap_injective
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
namespace PositivityTheory.Xgf.BaseChangeTangents
section Comb
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] {R : Type} [CommRing R] {x : Sp R ⟶ S}
end Comb
section BC
variable {V K : Type} [CommRing V] [CommRing K] (VK : V →+* K) {G : Over (Sp V)} [GrpObj G] {G' : Over (Sp K)}
  [GrpObj G'] {φ' : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap VK) φ')
private theorem prime_lemma_2 {R : Type} [CommRing R] (p : PrimeSpectrum (DualNumber R)) :
    PrimeSpectrum.comap (TrivSqZeroExt.fstHom R R R).toRingHom
      (PrimeSpectrum.comap (algebraMap R (DualNumber R)) p) = p := by
  ext x
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
  show algebraMap R (DualNumber R) x.fst ∈ p.asIdeal ↔ x ∈ p.asIdeal
  have hn : (x - algebraMap R (DualNumber R) x.fst) ^ 2 = 0 := by
    ext <;> simp [pow_two, TrivSqZeroExt.algebraMap_eq_inl]
  have hmem : x - algebraMap R (DualNumber R) x.fst ∈ p.asIdeal :=
    p.isPrime.mem_of_pow_mem 2 (by rw [hn]; exact p.asIdeal.zero_mem)
  constructor
  · intro hx
    simpa using p.asIdeal.add_mem hmem hx
  · intro hx
    simpa using p.asIdeal.sub_mem hx hmem
private theorem cancel_lemma {R B : Type} [CommRing R] [CommRing B] {X : Scheme.{0}} (j : R →+* B)
    (hj : Function.Injective j) (a b : Spec (CommRingCat.of R) ⟶ X) (c : Spec (CommRingCat.of R))
    (hc : a c = b c) (hsp : ∀ p : Spec (CommRingCat.of R), p ⤳ c)
    (e : Spec.map (CommRingCat.ofHom j) ≫ a = Spec.map (CommRingCat.ofHom j) ≫ b) : a = b := by
  obtain ⟨U, hU, hcU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show a c ∈ (⊤ : X.Opens) from trivial)
  haveI : IsAffine U := hU
  have ha : Set.range a ⊆ Set.range (Scheme.Opens.ι U) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact ((hsp p).map a.continuous).mem_open U.isOpen hcU
  have hb : Set.range b ⊆ Set.range (Scheme.Opens.ι U) := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact ((hsp p).map b.continuous).mem_open U.isOpen (hc ▸ hcU)
  rw [← IsOpenImmersion.lift_fac (Scheme.Opens.ι U) a ha, ← IsOpenImmersion.lift_fac (Scheme.Opens.ι U) b hb]
  congr 1
  apply ext_of_isAffine
  have e' : Spec.map (CommRingCat.ofHom j) ≫ IsOpenImmersion.lift (Scheme.Opens.ι U) a ha =
      Spec.map (CommRingCat.ofHom j) ≫ IsOpenImmersion.lift (Scheme.Opens.ι U) b hb := by
    rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc, Category.assoc, IsOpenImmersion.lift_fac,
      IsOpenImmersion.lift_fac, e]
  haveI : Mono (CommRingCat.ofHom j) := ConcreteCategory.mono_of_injective _ hj
  have hnat := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom j)
  haveI : Mono ((Spec.map (CommRingCat.ofHom j)).appTop ≫ (Scheme.ΓSpecIso _).hom) := by
    rw [hnat]
    infer_instance
  haveI : Mono (Spec.map (CommRingCat.ofHom j)).appTop := mono_of_mono _ (Scheme.ΓSpecIso _).hom
  rw [← cancel_mono (Spec.map (CommRingCat.ofHom j)).appTop]
  have := congrArg Scheme.Hom.appTop e'
  simpa using this
end BC
section Push
variable {S : Scheme.{0}} {K : Type} [CommRing K] {G : Over S} [GrpObj G] {G' : Over (Sp K)} [GrpObj G']
  {y₀ : Sp K ⟶ S} {φ : G'.left ⟶ G.left} (hp : IsGrpPullback G' G y₀ φ)
include hp
end Push
end PositivityTheory.Xgf.BaseChangeTangents
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
noncomputable section
open PositivityTheory PositivityTheory.Xgf PositivityTheory.Xgf.BaseChangeTangents
variable {V K : Type} [CommRing V] [CommRing K] (VK : V →+* K) {G : Over (Sp V)} [GrpObj G] {G' : Over (Sp K)}
  [GrpObj G'] {φ' : G'.left ⟶ G.left} (h : IsGrpPullback G' G (spMap VK) φ')
namespace PositivityTheory.Xgf.BaseChangeTangents
theorem _root_.solution [IsLocalRing V] (hVK : Function.Injective VK) {w w' : epsAt (𝟙 (Sp V)) ⟶ G}
    (hw : IsTanAt G _ w) (hw' : IsTanAt G _ w') (e : bcTan VK h w = bcTan VK h w') : w = w' := by
  have hl : spMap (dualMap VK) ≫ w.left = spMap (dualMap VK) ≫ w'.left := by
    rw [← bcTan_left VK h w, ← bcTan_left VK h w', e]
  have ht := hw.trans hw'.symm
  apply Over.OverMorphism.ext
  refine cancel_lemma (dualMap VK) (LieTangent.dualMap_injective hVK) w.left w'.left
    (PrimeSpectrum.comap (TrivSqZeroExt.fstHom V V V).toRingHom (IsLocalRing.closedPoint V)) ?_ ?_ hl
  · exact congrArg (fun f => f.base (IsLocalRing.closedPoint V)) ht
  · intro p
    rw [← prime_lemma_2 p]
    exact (IsLocalRing.specializes_closedPoint _).map (PrimeSpectrum.continuous_comap _)
end PositivityTheory.Xgf.BaseChangeTangents
