-- Prove2me | solution 1 for GlobalTheory.HkFam.kerSet_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:17:22.821799+00:00
-- url     : https://prove2.me/submissions/c7557f13-dd29-47cd-b2d2-89516322c8e8

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_a6.hex_69.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyHeckeCorrespondenceSchemeStatement
import Definitions.hex_85.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsogenyPullbackHeckeModuliObjectStatement
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HeckeQuotientClassifyingMapIsogenyUniqueStatement
import Definitions.hex_52.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGeomPtRangeEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_21.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueHeckeQuotientReducedBase
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_ab.hex_ea.Thm_GlobalTheory_ker_le_ker_of_range_subset_of_isReduced
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
open GlobalTheory GlobalTheory.HkFam
namespace GlobalTheory.HkFam
theorem _root_.solution {S : Scheme.{0}} {G G' C : Over S} [GrpObj G'] {ψ : G ⟶ G'} {j : C ⟶ G}
    [IsClosedImmersion j.left] (hP : IsPullback j (toUnit C) ψ η[G']) : KerSet ψ (Set.range j.left) := by
  intro k _ _ x z
  constructor
  · intro h
    have hl := hP.lift_fst z (toUnit _) h
    rintro _ ⟨a, rfl⟩
    exact ⟨(hP.lift z (toUnit _) h).left a, by rw [← Scheme.Hom.comp_apply, ← Over.comp_left, hl]⟩
  · intro h
    have : IsReduced (Over.mk x).left := inferInstanceAs (IsReduced (Spec _))
    have h4 : j.left.ker ≤ z.left.ker := ker_le_ker_of_range_subset_of_isReduced _ _ h
    have h3 := IsClosedImmersion.lift_fac _ _ h4
    let l : Over.mk x ⟶ C := Over.homMk (IsClosedImmersion.lift _ _ h4) (by
      rw [← Over.w j, ← Category.assoc, h3, Over.w])
    have hl : l ≫ j = z := Over.OverMorphism.ext h3
    rw [← hl, Category.assoc, hP.w, ← Category.assoc, toUnit_unique (l ≫ _) (toUnit _)]
    rfl
end GlobalTheory.HkFam
