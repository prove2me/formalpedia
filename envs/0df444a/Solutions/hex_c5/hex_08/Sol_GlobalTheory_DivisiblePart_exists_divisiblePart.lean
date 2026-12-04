-- Prove2me | solution 1 for GlobalTheory.DivisiblePart.exists_divisiblePart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:02:16.276539+00:00
-- url     : https://prove2.me/submissions/d4ce8988-b334-4c95-893f-9d335f716571

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_ec.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsClosedImageOfIsClosedSubgroup
import Definitions.hex_fb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricallyReducedOfPerfectField
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RingKrullDimOfEtaleMvPolynomial
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FinitePointsOfIsOpenImmersion
import Definitions.hex_2d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfSurjective
import Theorems.hex_1c.hex_ea.Thm_GlobalTheory_DivisiblePart_surjective_of_rationalPoints
import Theorems.hex_6e.hex_0e.Thm_GlobalTheory_DivisiblePart_geometricallyConnected_of_surjective
import Theorems.hex_23.hex_28.Thm_GlobalTheory_DivisiblePart_isIso_of_dim_le
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7a.hex_f8.Thm_GlobalTheory_AbelianSubgroupFinite_exists_lift_of_range_subset
import Theorems.hex_3a.hex_a1.Thm_GlobalTheory_AbelianSubgroupFinite_isCommMonObj_of_mono
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_ba.hex_14.Thm_GlobalTheory_ReducedSubgroup_exists_smooth_closed_subgroup
import Theorems.hex_b5.hex_f7.Thm_GlobalTheory_ReducedSubgroup_range_subset_of_points
import Theorems.hex_7b.hex_ce.Thm_GlobalTheory_TorsionDense_exists_pow_stable
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_14.hex_1a.Thm_GlobalTheory_exists_isClosed_image_of_isClosed_subgroup
import Theorems.hex_26.hex_82.Thm_GlobalTheory_isIntegral_of_smooth_of_geometricallyConnected
import Theorems.hex_5a.hex_ab.Thm_GlobalTheory_isNormalScheme_of_smooth
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.DivisiblePart
open RationalPoint
namespace GlobalTheory.DivisiblePart
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) (G : Over (Sp k)) [GrpObj G], SmConn G → ∃ (N : Over (Sp k)) (_ : GrpObj N) (ν : N ⟶ G), SmConn N ∧ IsMonHom ν ∧ IsClosedImmersion ν.left ∧ (∀ y : (𝟙_ (Over (Sp k)) ⟶ N), ∃ x : (𝟙_ (Over (Sp k)) ⟶ N), x ^ p = y) ∧ (∀ (x : (𝟙_ (Over (Sp k)) ⟶ G)) (n : ℕ), n.Coprime p → n ≠ 0 → x ^ n = 1 → ∃ y, y ≫ ν = x) ∧ (∀ F : G ⟶ G, IsMonHom F → ∃ F' : N ⟶ N, IsMonHom F' ∧ F' ≫ ν = ν ≫ F) ∧ ∀ g, SmoothOfRelativeDimension g G.hom → ∃ g', SmoothOfRelativeDimension g' N.hom ∧ (g ≤ g' → IsIso ν) := by
  intro k _ _ p G _ ⟨hc, hs, hsep, hqc, hgc⟩
  obtain ⟨a, ha⟩ := TorsionDense.exists_pow_stable G p ⊤ Set.univ isClosed_univ (by simp)
  have hpow : ∀ n : ℕ, IsMonHom (𝟙 G ^ n) := fun n => by
    induction n with
    | zero =>
      rw [pow_zero]
      exact inferInstanceAs (IsMonHom (toUnit G ≫ η[G]))
    | succ n ih =>
      rw [pow_succ]
      exact inferInstanceAs (IsMonHom (lift (𝟙 G ^ n) (𝟙 G) ≫ μ[G]))
  obtain ⟨Z, hZ, h⟩ := exists_isClosed_image_of_isClosed_subgroup k G G (𝟙 G ^ (p ^ a))
    (hpow _) inferInstance inferInstance inferInstance inferInstance ⊤ Set.univ isClosed_univ
    (by simp)
  replace h : ∀ y : 𝟙_ (Over (Sp k)) ⟶ G, (∃ x, x ^ (p ^ a) = y) ↔ Set.range y.left ⊆ Z := by
    intro y
    rw [← h]
    simp only [MonObj.comp_pow, Category.comp_id, Subgroup.mem_top, true_and]
  let φ : (𝟙_ (Over (Sp k)) ⟶ G) →* (𝟙_ (Over (Sp k)) ⟶ G) :=
    have := hpow (p ^ a)
    MonoidHom.mk' (fun x => x ≫ 𝟙 G ^ (p ^ a)) fun x y => MonObj.mul_comp x y _
  obtain ⟨N, _, ν, hν, hνc, hNs, hr⟩ :=
    ReducedSubgroup.exists_smooth_closed_subgroup k G inferInstance φ.range Z hZ (fun x => by
      rw [← h, MonoidHom.mem_range]
      simp only [φ, MonoidHom.mk'_apply, MonObj.comp_pow, Category.comp_id])
  have : Mono ν := (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono ν.left))
  have hw : N.hom = ν.left ≫ G.hom := (Over.w ν).symm
  have hNsep : IsSeparated N.hom := by rw [hw]; infer_instance
  have hNqc : QuasiCompact N.hom := by rw [hw]; infer_instance
  have hGi : IsIntegral G.left := isIntegral_of_smooth_of_geometricallyConnected G.hom
  have hNr : IsReduced N.left :=
    have := isNormalScheme_of_smooth N.hom
    IsNormalScheme.isReduced
  have hlift : ∀ {T : Over (Sp k)} [IsReduced T.left] [LocallyOfFiniteType T.hom] (g : T ⟶ G),
      (∀ x : 𝟙_ (Over (Sp k)) ⟶ T, ∃ y, y ^ (p ^ a) = x ≫ g) → ∃ l : T ⟶ N, l ≫ ν = g := by
    intro T _ _ g hg
    obtain ⟨l, hl⟩ := AbelianSubgroupFinite.exists_lift_of_range_subset g.left ν.left
      (hr ▸ ReducedSubgroup.range_subset_of_points g hZ fun x => (h _).1 (hg x))
    refine ⟨Over.homMk l ?_, Over.OverMorphism.ext hl⟩
    rw [← ν.w, ← Category.assoc, hl, g.w]
  have hmem : ∀ x : 𝟙_ (Over (Sp k)) ⟶ N, ∃ y, y ^ (p ^ a) = x ≫ ν := fun x => by
    rw [h, ← hr]
    rintro _ ⟨t, rfl⟩
    exact ⟨x.left t, rfl⟩
  obtain ⟨l, hl⟩ := hlift (𝟙 G ^ (p ^ a)) fun x => ⟨x, by rw [MonObj.comp_pow, Category.comp_id]⟩
  have hl' : ∀ x : 𝟙_ (Over (Sp k)) ⟶ G, (x ≫ l) ≫ ν = x ^ (p ^ a) := fun x => by
    rw [Category.assoc, hl, MonObj.comp_pow, Category.comp_id]
  have : Surjective l.left := surjective_of_rationalPoints l fun y => by
    obtain ⟨x, hx⟩ := hmem y
    exact ⟨x, by rw [← cancel_mono ν, hl', hx]⟩
  have hNgc : GeometricallyConnected N.hom := by
    have : GeometricallyConnected (l.left ≫ N.hom) := by rw [Over.w l]; exact hgc
    exact geometricallyConnected_of_surjective l.left N.hom
  refine ⟨N, _, ν, ⟨AbelianSubgroupFinite.isCommMonObj_of_mono ν, hNs, hNsep, hNqc, hNgc⟩, hν, hνc,
    fun y => ?_, fun x n hn hn0 hx => ?_, fun F hF => ?_, fun g hg => ?_⟩
  · obtain ⟨x, hx⟩ := hmem y
    obtain ⟨z, -, hz⟩ := ha x trivial
    refine ⟨z ≫ l, ?_⟩
    rw [← cancel_mono ν, MonObj.pow_comp, hl', ← pow_mul, ← pow_succ, hz, hx]
  · have hco : (p ^ a).Coprime (orderOf x) :=
      (Nat.Coprime.pow_left a hn.symm).coprime_dvd_right (orderOf_dvd_of_pow_eq_one hx)
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hco
    exact ⟨(x ^ m) ≫ l, by rw [hl', ← pow_mul, mul_comm, pow_mul, hm]⟩
  · obtain ⟨F', hF'⟩ := hlift (ν ≫ F) fun x => by
      obtain ⟨y, hy⟩ := hmem x
      exact ⟨y ≫ F, by rw [← MonObj.pow_comp, hy, Category.assoc]⟩
    refine ⟨F', ⟨?_, ?_⟩, hF'⟩
    · rw [← cancel_mono ν, Category.assoc, hF', IsMonHom.one_hom, IsMonHom.one_hom]
    · rw [← cancel_mono ν, Category.assoc, hF', IsMonHom.mul_hom, Category.assoc,
        IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, hF']
  · have hNi : IsIntegral N.left := isIntegral_of_smooth_of_geometricallyConnected N.hom
    obtain ⟨g', hg'⟩ := exists_dim_of_preconnected N.hom (Classical.arbitrary _)
    refine ⟨g', hg', fun hle => ?_⟩
    have : IsIso ν.left := isIso_of_dim_le ν.left G.hom hg (hw ▸ hg') hle
    have : IsIso ((Over.forget _).map ν) := this
    exact isIso_of_reflects_iso ν (Over.forget _)
end GlobalTheory.DivisiblePart
