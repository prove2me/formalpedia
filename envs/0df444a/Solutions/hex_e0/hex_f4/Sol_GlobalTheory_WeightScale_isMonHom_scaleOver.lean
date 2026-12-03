-- Prove2me | solution 1 for GlobalTheory.WeightScale.isMonHom_scaleOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:05:25.561596+00:00
-- url     : https://prove2.me/submissions/632951ad-1307-4b50-abc0-8a17db9d6461

import Mathlib
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Theorems.hex_1f.hex_57.Thm_GlobalTheory_WeightScale_ptOver_scaleOver
import Theorems.hex_6d.hex_76.Thm_GlobalTheory_WeightScale_over_hom_ext_of_isLocalRing
import Theorems.hex_b8.hex_3f.Thm_GlobalTheory_WeightScale_exists_isSumTriple
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_63.hex_31.Thm_GlobalTheory_WeightScale_curve_map_eq
import Theorems.hex_ce.hex_4f.Thm_GlobalTheory_WeightScale_isSumTriple_triple
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
noncomputable section
open GlobalTheory GlobalTheory.WeightScale
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) {u : R} (hu : IsUnit u)
  (hW : curve u W = W)
namespace GlobalTheory.WeightScale
theorem _root_.solution [W.IsElliptic] : IsMonHom (scaleOver W hu hW) := by
  have key : μ[schemeOver W] ≫ scaleOver W hu hW =
      (scaleOver W hu hW ⊗ₘ scaleOver W hu hW) ≫ μ[schemeOver W] :=
    over_hom_ext_of_isLocalRing fun A _ _ _ x => by
      rw [← lift_comp_fst_snd x, lift_map_assoc, ← Category.assoc]
      obtain ⟨P, hP, eP⟩ := exists_eq_ptOver W (x ≫ fst _ _)
      obtain ⟨Q, hQ, eQ⟩ := exists_eq_ptOver W (x ≫ snd _ _)
      obtain ⟨S, hS, h⟩ := exists_isSumTriple W hP hQ
      rw [eP, eQ, ← Hom.mul_def, ← Hom.mul_def, ptOver_mul_ptOver W hP hQ hS h, ptOver_scaleOver,
        ptOver_scaleOver, ptOver_scaleOver]
      exact (ptOver_mul_ptOver W _ _ _ (isSumTriple_triple (curve_map_eq _ hW) h)).symm
  refine ⟨?_, key⟩
  have e : (η[schemeOver W] * η[schemeOver W]) ≫ scaleOver W hu hW =
      (η[schemeOver W] ≫ scaleOver W hu hW) * (η[schemeOver W] ≫ scaleOver W hu hW) := by
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, key, lift_map_assoc]
  have h1 : η[schemeOver W] = 1 := by rw [Hom.one_def, toUnit_unit, Category.id_comp]
  rw [h1] at e ⊢
  rw [_root_.mul_one] at e
  exact mul_eq_left.1 e.symm
end GlobalTheory.WeightScale
