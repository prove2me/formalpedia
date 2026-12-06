-- Prove2me | solution 1 for GlobalTheory.Models.FamTest.hom_comp_eSec
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:32.312601+00:00
-- url     : https://prove2.me/submissions/5e0ba566-bd98-4505-a718-4be60d5b6dbd

import Mathlib
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_05.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArcBaseExamples
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_bf.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseTorsionAndEqOne
import Definitions.hex_99.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabMapOfLbIso
import Definitions.hex_15.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPolAVGenericFibre
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_2c.hex_13.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsGeometricPoint
import Theorems.hex_1b.hex_be.Thm_GlobalTheory_Models_FamTest_exists_geom_specializes
import Theorems.hex_60.hex_9f.Thm_GlobalTheory_Models_FamTest_point_eq_one
import Theorems.hex_ba.hex_02.Thm_GlobalTheory_isReduced_of_smooth_of_isReduced
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
open scoped CategoryTheory.Obj TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Models GlobalTheory.Models.FamTest
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {Xo : ∀ l : Level H, Moduli D l} {n N : ℕ}
variable {S : Scheme.{0}} {s : S ⟶ Sp (RZ H n N)} {t : SAB H S} {lv}
theorem solution (h₁ : Out.Laws) (h₂ : Out.Laws2) (h : FullObj (Test.zeroDatum H) s t lv) [IsReduced S] [Flat s] :
    t.G.hom ≫ eSec t.G = 𝟙 _ := by
  have := t.semi.smooth
  have := t.semi.separated
  have : IsReduced t.G.left := isReduced_of_smooth_of_isReduced t.G.hom
  have he : eSec t.G ≫ t.G.hom = 𝟙 S := Over.w η[t.G]
  suffices IsDominant (equalizer.ι (t.G.hom ≫ eSec t.G) (𝟙 _)) from
    ext_of_isDominant_of_isSeparated t.G.hom (by rw [Category.assoc, he]; simp) _ (equalizer.condition _ _)
  refine ⟨fun y => ?_⟩
  obtain ⟨k, _, _, _, z, q, hz⟩ := exists_geom_specializes (t.G.hom ≫ s) y
  have e := (point_eq_one h₁ h₂ h z).symm.trans (Category.comp_id z).symm
  refine closure_mono (Set.singleton_subset_iff.2 ?_) hz.mem_closure
  refine ⟨equalizer.lift z e q, ?_⟩
  rw [← Scheme.Hom.comp_apply, equalizer.lift_ι]
