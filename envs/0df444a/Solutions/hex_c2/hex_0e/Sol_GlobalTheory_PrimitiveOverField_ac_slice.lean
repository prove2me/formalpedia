-- Prove2me | solution 1 for GlobalTheory.PrimitiveOverField.ac_slice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:55:25.886217+00:00
-- url     : https://prove2.me/submissions/3c811871-6295-4c7a-b6c0-068b2259f99a

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_VeryAmpleByOfRelAmple
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_4e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthBallQuotientEqSumMulFdeg
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFinAffineCover
import Definitions.hex_fa.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CechComplexAcyclicPrimitiveNontrivialAlgClosedStatement
import Definitions.hex_8b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LineBundleProductAcyclicOfAffineBaseAcyclicStatement
import Definitions.hex_aa.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SubsingletonOfForallIsMaximalSmulEqZero
import Definitions.hex_f6.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPointPrimitiveBundleEqTranslatePpav
import Theorems.hex_b4.hex_ae.Thm_GlobalTheory_PrimitiveOverField_ac_fibre_iff
import Theorems.hex_c0.hex_55.Thm_GlobalTheory_PrimitiveOverField_family_fibres
import Theorems.hex_f6.hex_9b.Thm_GlobalTheory_AbLaw_cechLB_acyclic_iff_fibres
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PrimitiveOverField
open GlobalTheory.CechPic
variable {K : Type} [Field K] {A Z : Scheme.{0}} {g : A ⟶ Spec (CommRingCat.of K)} {p q : Z ⟶ A}
  {R : Type} [CommRing R] {t : Spec (CommRingCat.of R) ⟶ A} {Y : Scheme.{0}} {π : Y ⟶ Z}
  {f : Y ⟶ Spec (CommRingCat.of R)} {F : LB Z}
variable [IsAlgClosed K] [Smooth g]
omit [IsAlgClosed K]
namespace GlobalTheory.PrimitiveOverField
theorem _root_.solution
    (hproj : ∀ (R : Type) [CommRing R] (u : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of K)) (X : Scheme.{0})
      (π : X ⟶ A) (f : X ⟶ Spec (CommRingCat.of R)), IsPullback π f g u → IsProjBy f)
    (hpq : IsPullback p q g g) (hF : F.IsLB)
    (H : ∀ (R : Type) [CommRing R] (t : Spec (CommRingCat.of R) ⟶ A) (Y : Scheme.{0}) (π : Y ⟶ Z)
      (f : Y ⟶ Spec (CommRingCat.of R)), IsPullback π f p t → IsOpenImmersion t → Ac f (F.pull π))
    (x : Spec (CommRingCat.of K) ⟶ A) (hx : x ≫ g = 𝟙 _) (s : A ⟶ Z) (hp : s ≫ p = g ≫ x) (hq : s ≫ q = 𝟙 A) :
    Ac g (F.pull s) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := A.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (x (IsLocalRing.closedPoint K))) isOpen_univ
  replace hU : IsAffineOpen U := hU
  let t : Spec (CommRingCat.of Γ(A, U)) ⟶ A := IsAffineOpen.fromSpec hU
  have : IsOpenImmersion t := inferInstanceAs (IsOpenImmersion (IsAffineOpen.fromSpec hU))
  have hr : Set.range x ⊆ Set.range t := by
    rintro _ ⟨a, rfl⟩
    have : a = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [this]
    exact (IsAffineOpen.range_fromSpec hU).ge hxU
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift t x hr)
  have e : Spec.map (CommRingCat.ofHom φ.hom) ≫ t = x :=
    (congrArg (· ≫ t) hφ).trans (IsOpenImmersion.lift_fac t x hr)
  have hπ := IsPullback.of_hasPullback p t
  obtain ⟨hN, hfl, hpr⟩ := family_fibres hproj hpq hπ
  have h₀ := IsPullback.of_hasPullback (pullback.snd p t) (Spec.map (CommRingCat.ofHom φ.hom))
  exact (ac_fibre_iff hpq hπ hF φ.hom (by rw [e, hx]) s (by rw [e, hp]) hq h₀).1
    ((cechLB_acyclic_iff_fibres _ _ _ hfl hpr _ (pull_isLB hF _)).2 (H _ t _ _ _ hπ this) K φ.hom _ _ _ h₀)
end GlobalTheory.PrimitiveOverField
