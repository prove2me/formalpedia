-- Prove2me | solution 1 for GlobalTheory.PsiAbelian.fixed_of_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:36:36.536243+00:00
-- url     : https://prove2.me/submissions/5fcd16a3-2269-4a91-a304-884f9b0b9cc3

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtensionStatement
import Definitions.hex_06.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReductionStatement
import Definitions.hex_54.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkUInvariantUnderFieldEmbeddingStatement
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnAbelianLocusUniformisation
import Theorems.hex_bc.hex_3b.Thm_GlobalTheory_PsiAbelian_pow_eq_one_iff_of_pull
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.PsiAbelian
namespace GlobalTheory.PsiAbelian
theorem _root_.solution {R T F : Type} [CommRing R] [IsDomain R] [CommRing T] [Field F] [Algebra R T] [Algebra T F]
    [Algebra (FractionRing R) F]
    (hc : (algebraMap T F).comp (algebraMap R T) = (algebraMap (FractionRing R) F).comp (algebraMap R _))
    {G : Over (Sp R)} [GrpObj G] {A : Over (Sp (FractionRing R))} [GrpObj A] {Φ : A.left ⟶ G.left}
    (hp : IsGrpPullback A G (jK R) Φ) (T' : Subalgebra T F) {k : ℕ}
    (hT : ∀ x : Over.mk (spMap (algebraMap T F)) ⟶ (Over.pullback (spMap (algebraMap R T))).obj G, x ^ k = 1 →
      ∃ x' : Sp T' ⟶ ((Over.pullback (spMap (algebraMap R T))).obj G).left, spMap (T'.val.toRingHom) ≫ x' = x.left)
    (σ : F →ₐ[FractionRing R] F) (hσ : ∀ x ∈ T', σ x = x) (x : TFK (R := R) F ⟶ A) (hx : x ^ k = 1) :
    x.left = spMap σ.toRingHom ≫ x.left := by
  have sq : spMap (algebraMap T F) ≫ spMap (algebraMap R T) = jFK (R := R) F ≫ jK R := by
    rw [← spMap_comp, hc, spMap_comp]
  have w : x.left ≫ A.hom = jFK (R := R) F := Over.w x
  let x₀ : Over.mk (jFK (R := R) F ≫ jK R) ⟶ G := Over.homMk (x.left ≫ Φ) (by
    show (x.left ≫ Φ) ≫ G.hom = jFK (R := R) F ≫ jK R
    rw [Category.assoc, hp.1.w, ← Category.assoc, w])
  have h₀ : x₀ ^ k = 1 := (pow_eq_one_iff_of_pull rfl hp (x := x₀) (x' := x) rfl).1 hx
  let x₁ : Over.mk (spMap (algebraMap T F)) ⟶ (Over.pullback (spMap (algebraMap R T))).obj G :=
    Over.homMk (pullback.lift x₀.left (spMap (algebraMap T F)) ((Over.w x₀).trans sq.symm)) (pullback.lift_snd _ _ _)
  have e₁ : x₁.left ≫ pullback.fst G.hom (spMap (algebraMap R T)) = x₀.left := pullback.lift_fst _ _ _
  obtain ⟨x', hx'⟩ := hT x₁ ((pow_eq_one_iff_of_pull sq (isGrpPullback_pullback G _) e₁).2 h₀)
  have s₁ : spMap σ.toRingHom ≫ spMap T'.val.toRingHom = spMap T'.val.toRingHom := by
    rw [← spMap_comp]
    congr 1
    ext a
    exact hσ a a.2
  have s₂ : spMap σ.toRingHom ≫ jFK (R := R) F = jFK (R := R) F := by
    refine (spMap_comp _ _).symm.trans ?_
    congr 1
    ext a
    exact σ.commutes a
  have s₃ : spMap σ.toRingHom ≫ x₁.left = x₁.left := by
    rw [← hx']
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x') s₁)
  refine hp.1.hom_ext ?_ ?_
  · have := congrArg (· ≫ pullback.fst G.hom (spMap (algebraMap R T))) s₃
    exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) e₁.symm)).trans
      (((Category.assoc _ _ _).symm.trans this).trans e₁)).symm
  · exact (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) w)).trans (s₂.trans w.symm)).symm
end GlobalTheory.PsiAbelian
