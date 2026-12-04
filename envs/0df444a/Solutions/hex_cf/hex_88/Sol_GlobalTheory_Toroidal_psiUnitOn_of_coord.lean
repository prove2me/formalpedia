-- Prove2me | solution 1 for GlobalTheory.Toroidal.psiUnitOn_of_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:33:39.432182+00:00
-- url     : https://prove2.me/submissions/f65356f5-ad8d-4ebb-b2de-0b12488b6b63

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcVarZpowInjective
import Definitions.hex_18.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_TrFormBaseChangeNondegenerate
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfIsDiscreteValuationRing
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_e0.hex_de.Thm_GlobalTheory_PsiCoordLocal_exists_trans
import Theorems.hex_b7.hex_64.Thm_GlobalTheory_PsiCoordLocal_generic_le
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {R : Type} [CommRing R] [IsDomain R] {m : ℕ}
variable {Dg : DegPre R} {t : Fin m → R} {β : Fin m → LinearMap.BilinForm ℤ Dg.X}
namespace GlobalTheory.Toroidal
theorem _root_.solution {y : Dg.X} {r : R} (hr : PsiCoord Dg y r) {U : Set (Sp R)}
    (hU : ∀ p ∈ U, r ∉ p.asIdeal) : PsiUnitOn Dg y U := by
  intro j' V hV hVU hj' h'
  obtain ⟨j, hj, h, e⟩ := hr
  have h₂ : V ≤ (Dg.c y).left ⁻¹ᵁ Dg.P.L.U (j PUnit.unit) := le_top.trans hj
  have k : ((jK R).app V).hom (DegPre.toOpen (R := R) V r) =
      ((TK R).left.presheaf.map (homOfLE (PsiCoordLocal.generic_le Dg y j h₂)).op).hom ((Dg.psi y).s j).val := by
    have := congrArg ((TK R).left.presheaf.map (homOfLE ((jK R).preimage_mono (le_top : V ≤ ⊤))).op).hom e
    rw [Cartier.resG_resG] at this
    rw [← this]
    refine Eq.trans ?_ (Cartier.app_resG (jK R) (le_top : V ≤ ⊤) _)
    exact congrArg _ (Cartier.resG_resG (X := Sp R) (le_top : (⊤ : (Sp R).Opens) ≤ ⊤) (le_top : V ≤ ⊤)
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)).symm
  obtain ⟨u, hu⟩ := PsiCoordLocal.exists_trans Dg y j' j hj' h₂ h' (PsiCoordLocal.generic_le Dg y j h₂)
  refine ⟨u * DegPre.toOpen (R := R) V r, u.isUnit.mul ?_, ?_⟩
  · refine (Sp R).toRingedSpace.isUnit_of_isUnit_germ V _ fun x hx => ?_
    refine ((Sp R).mem_basicOpen _ x hx).1 ?_
    have c : (Sp R).basicOpen (DegPre.toOpen (R := R) V r) =
        V ⊓ (Sp R).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := (Sp R).basicOpen_res _ _
    rw [c, basicOpen_eq_of_affine]
    exact ⟨hx, hU x (hVU hx)⟩
  · rw [map_mul, k]
    exact (congrArg Units.val hu).symm
end GlobalTheory.Toroidal
