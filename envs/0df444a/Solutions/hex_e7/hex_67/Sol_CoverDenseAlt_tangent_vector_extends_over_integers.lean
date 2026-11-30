-- Prove2me | solution 1 for CoverDenseAlt.tangent_vector_extends_over_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:02:29.778408+00:00
-- url     : https://prove2.me/submissions/e89a0988-5052-4d6b-ae3d-269d57f18580

import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9f.hex_5b.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_TangentVectorExtendsOverIntegers
import Theorems.hex_e5.hex_7e.Thm_P2M_CoverDenseAlt_dualMap_comp_dualMap__0f962093e460
import Theorems.hex_c2.hex_b6.Thm_CoverDenseAlt_dualMap_comp_epsMul_ample_line_bundles
import Theorems.hex_c3.hex_70.Thm_CoverDenseAlt_spMap_comp_spMap_ample_line_bundles
import Theorems.hex_c2.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_LieBaseChange_existsUnique_semilinear_lifts
import Theorems.hex_92.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_smul
import Theorems.hex_84.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_smul
import Theorems.hex_96.hex_6e.Thm_GlobalTheory_CompanionTheory_Ar_LieProj_lie_finite_projective_baseChange
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open CoverDenseAlt
namespace CoverDenseAlt
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K] [IsFractionRing O K] (S : Scheme.{0}) (x : Sp O ⟶ S) (G : Over S) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] (E : Type) [AddCommGroup E] [Module O E] (M : LieModel G x E) (v : epsAt (spMap (algebraMap O K) ≫ x) ⟶ G), IsTanAt G _ v → (∀ (P : Ideal O) [P.IsMaximal] (c : Localization.AtPrime P →+* K), c.comp (algebraMap O _) = algebraMap O K → ∃ w : epsAt (spMap (algebraMap O (Localization.AtPrime P)) ≫ x) ⟶ G, IsTanAt G _ w ∧ v.left = spMap (dualMap c) ≫ w.left) → ∃ e, M.Lifts (algebraMap O K) (𝟙 G.left) e v := by
  intro O K _ _ _ _ _ S x G _ _ _ E _ _ M v hv hloc
  obtain ⟨EK, _, _, ⟨MK⟩⟩ := lieModel_exists S G K (spMap (algebraMap O K) ≫ x)
  obtain ⟨jK, hjK, -⟩ := LieBaseChange.existsUnique_semilinear_lifts S G O K (algebraMap O K) x E EK M MK
  obtain ⟨eK, rfl⟩ := MK.onto v hv
  let I : Ideal O :=
    { carrier := {a | ∃ e, jK e = algebraMap O K a • eK}
      add_mem' := by
        rintro a b ⟨e, he⟩ ⟨e', he'⟩
        exact ⟨e + e', by rw [map_add, he, he', map_add, add_smul]⟩
      zero_mem' := ⟨0, by rw [map_zero, map_zero, zero_smul]⟩
      smul_mem' := by
        rintro a b ⟨e, he⟩
        refine ⟨a • e, ?_⟩
        rw [jK.map_smulₛₗ, he, smul_eq_mul, map_mul, mul_smul] }
  suffices h1 : (1 : O) ∈ I by
    obtain ⟨e, he⟩ := h1
    rw [map_one, one_smul] at he
    refine ⟨e, ?_⟩
    rw [← he]
    exact hjK e
  by_contra h1
  obtain ⟨P, hP, hIP⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one I).2 h1)
  have hunit : ∀ y : P.primeCompl, IsUnit (algebraMap O K y) := by
    intro y
    refine IsUnit.mk0 _ ?_
    intro h0
    have h2 : (y : O) = 0 := IsFractionRing.injective O K (by rw [h0, map_zero])
    exact y.2 (h2 ▸ P.zero_mem)
  let c : Localization.AtPrime P →+* K := IsLocalization.lift hunit
  have hc : c.comp (algebraMap O (Localization.AtPrime P)) = algebraMap O K := IsLocalization.lift_comp hunit
  obtain ⟨w, hw, hvw⟩ := hloc P c hc
  obtain ⟨EP, _, _, ⟨MP⟩⟩ := lieModel_exists S G (Localization.AtPrime P)
    (spMap (algebraMap O (Localization.AtPrime P)) ≫ x)
  obtain ⟨jP, hjP, -⟩ := LieBaseChange.existsUnique_semilinear_lifts S G O (Localization.AtPrime P)
    (algebraMap O (Localization.AtPrime P)) x E EP M MP
  obtain ⟨eP, rfl⟩ := MP.onto w hw
  letI : Module O EP := Module.compHom EP (algebraMap O (Localization.AtPrime P))
  haveI : IsScalarTower O (Localization.AtPrime P) EP := ⟨fun a b m => by
    rw [Algebra.smul_def, mul_smul]
    rfl⟩
  let β : E →ₗ[O] EP :=
    { toFun := jP
      map_add' := map_add jP
      map_smul' := fun a e => by
        rw [jP.map_smulₛₗ]
        rfl }
  have hbc : IsBaseChange (Localization.AtPrime P) β :=
    (LieProj.lie_finite_projective_baseChange S G O x E M).2.2 (Localization.AtPrime P) EP MP β
      (fun e => by
        have h2 := hjP e
        simp only [LieModel.Lifts, Category.comp_id] at h2
        exact h2)
  haveI : IsLocalizedModule P.primeCompl β :=
    (isLocalizedModule_iff_isBaseChange P.primeCompl (Localization.AtPrime P) β).2 hbc
  obtain ⟨⟨e, s⟩, hes⟩ := IsLocalizedModule.surj P.primeCompl β eP
  have hes' : jP e = algebraMap O (Localization.AtPrime P) (s : O) • eP := hes.symm
  have hmem : (s : O) ∈ I := by
    refine ⟨e, ?_⟩
    apply MK.inj
    apply Over.OverMorphism.ext
    have h1 := hjK e
    have h2 := hjP e
    simp only [LieModel.Lifts, Category.comp_id] at h1 h2
    have h3 : (MK.pt (jK e)).left = spMap (dualMap c) ≫ (MP.pt (jP e)).left := by
      rw [h1, h2, ← Category.assoc, spMap_comp_spMap_ample_line_bundles, dualMap_comp_dualMap', hc]
    rw [h3, hes', MP.smul, MK.smul, hvw, ← Category.assoc, ← Category.assoc]
    congr 1
    have h4 := spMap_comp_spMap_ample_line_bundles (GlobalTheory.CompanionTheory.Ar.epsMul (algebraMap O (Localization.AtPrime P) (s : O))) (dualMap c)
    have h5 := spMap_comp_spMap_ample_line_bundles (dualMap c) (GlobalTheory.CompanionTheory.Ar.epsMul (c (algebraMap O (Localization.AtPrime P) (s : O))))
    rw [← RingHom.comp_apply c, hc] at h5
    simp only [spMap] at h4 h5 ⊢
    rw [h4, dualMap_comp_epsMul_ample_line_bundles, h5]
    rw [← RingHom.comp_apply c, hc]
  exact s.2 (hIP hmem)
end CoverDenseAlt
