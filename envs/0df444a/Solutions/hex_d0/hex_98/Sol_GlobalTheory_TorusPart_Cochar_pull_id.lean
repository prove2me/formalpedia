-- Prove2me | solution 1 for GlobalTheory.TorusPart.Cochar.pull_id
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:08:30.997684+00:00
-- url     : https://prove2.me/submissions/6849b7fb-85cc-4305-b003-fff1824b85f8

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_30.hex_c4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_PullGt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_3b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnifNontrivialTorus
import Definitions.hex_ee.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyTorusExtensionOfIsAlgClosed
import Theorems.hex_70.hex_eb.Thm_GlobalTheory_TorusPart_Cochar_eq_pull_iff
import Theorems.hex_62.hex_2b.Thm_GlobalTheory_TorusPart_bcMap_id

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SplitTorus (torusMap bcMap bcIso)
open GlobalTheory GlobalTheory.TorusPart
variable {S S' S'' : Scheme.{0}}
variable {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G'] {G'' : Over S''} [GrpObj G'']
  {f : S' ⟶ S} {φ : G'.left ⟶ G.left} {X : Type} [AddCommGroup X]
variable [IsCommMonObj G] [IsCommMonObj G'] [IsCommMonObj G'']
open GlobalTheory.TorusPart.Cochar
theorem solution (h : IsGrpPullback G G (𝟙 S) (𝟙 G.left)) (l : Cochar G) : pull h l = l := by
  exact ((eq_pull_iff h l l).2 (by rw [bcMap_id, Category.id_comp, Category.comp_id])).symm
