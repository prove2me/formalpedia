-- Prove2me | solution 1 for GlobalTheory.WeierstrassCurve.IsAddLawHom.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:16.709049+00:00
-- url     : https://prove2.me/submissions/f835bff6-9e01-449e-90c5-2ad5ed5547f9

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddXYZOrChordXYZOrOriginXYZNeZero
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_5c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsEqPtHomOfIsLocalRing
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_ce.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsGrpObjIsAddLawHom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_46.hex_8d.Thm_GlobalTheory_WeierstrassCurve_isSumTriple_addXYZ
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_WeierstrassCurve_isSumTriple_diagXYZ
import Theorems.hex_b8.hex_98.Thm_GlobalTheory_exists_eq_ptHom_of_isLocalRing
import Theorems.hex_99.hex_22.Thm_GlobalTheory_hom_ext_of_localRing_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
open GlobalTheory GlobalTheory.WeierstrassCurve
variable {R : Type} [CommRing R] (W : _root_.WeierstrassCurve R)
variable [W.IsElliptic]
namespace GlobalTheory.WeierstrassCurve
namespace IsAddLawHom
theorem _root_.solution {m m' : schemeOver W ⊗ schemeOver W ⟶ schemeOver W}
    (h : IsAddLawHom W m) (h' : IsAddLawHom W m') : m = m' := by
  refine Over.OverMorphism.ext ?_
  refine hom_ext_of_localRing_points _ _ _ _
    fun A _ _ (t : Sp A ⟶ (schemeOver W ⊗ schemeOver W).left) => ?_
  obtain ⟨g, hg⟩ := Spec.map_surjective (t ≫ (schemeOver W ⊗ schemeOver W).hom)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : R →+* A, t ≫ (schemeOver W ⊗ schemeOver W).hom = spMap ρ :=
    ⟨g.hom, hg.symm⟩
  let t' : Over.mk (spMap ρ) ⟶ schemeOver W ⊗ schemeOver W := Over.homMk t hρ
  obtain ⟨P, hP, eP⟩ := exists_eq_ptHom_of_isLocalRing R W A ρ (t' ≫ fst _ _).left
    (Over.w (t' ≫ fst _ _))
  obtain ⟨Q, hQ, eQ⟩ := exists_eq_ptHom_of_isLocalRing R W A ρ (t' ≫ snd _ _).left
    (Over.w (t' ≫ snd _ _))
  let : Algebra R A := ρ.toAlgebra
  obtain ⟨S, hS, hS', -⟩ := exists_ptOver_mul_ptOver_eq W (A := A) hP hQ
  have hs : IsSumTriple (W.map ρ) P Q S := by
    rcases hS' with rfl | rfl
    exacts [isSumTriple_addXYZ hP.equation hQ.equation, isSumTriple_diagXYZ hP.equation hQ.equation]
  have e := h A ρ P Q S hP hQ hS ⟨hs.add, hs.diag⟩ _ _ eP eQ
  have e' := h' A ρ P Q S hP hQ hS ⟨hs.add, hs.diag⟩ _ _ eP eQ
  rw [lift_comp_fst_snd] at e e'
  exact e.trans e'.symm
end IsAddLawHom
end GlobalTheory.WeierstrassCurve
