-- Prove2me | Theorems.hex_33.hex_7b.Thm_P2M_GlobalTheory_RosatiPower_rosati__comp_733c9083c893
-- name    : P2M_GlobalTheory_RosatiPower_rosati__comp_733c9083c893
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:01:47.742012+00:00
-- url     : https://prove2.me/theorems/337b446a-5960-5534-8894-d9697ca882b8
-- title:
--   P2 M Global Theory Rosati Power rosati  comp 733c9083c893: P2 M Global Theory Rosati Power rosati  comp 733c9083c893
-- statement:
--   The P2 M Global Theory Rosati Power rosati  comp 733c9083c893 construction uses the P2 M Global Theory Rosati Power rosati  comp 733c9083c893 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/RosatiAdjPow.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/RosatiAdjPow.lean#L36-L46

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_3f.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BoxSymIsSymmetry
import Definitions.hex_f5.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_RosatiAdjPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.RosatiPower
variable {S : Scheme.{0}} {G' G : Over S} [GrpObj G'] [GrpObj G]

theorem P2M_GlobalTheory_RosatiPower_rosati__comp_733c9083c893 (q : G' ⟶ G) [IsMonHom q] {f g : G ⟶ G} {f' g' : G' ⟶ G'}
    (hf : f' ≫ q = q ≫ f) (hg : g' ≫ q = q ≫ g) (k : Fin 6) :
    rosatiφ G' f' g' k ≫ q.left = (q ⊗ₘ q).left ≫ rosatiφ G f g k := by sorry

alias «GlobalTheory».«RosatiPower».«rosatiφ_comp» := P2M_GlobalTheory_RosatiPower_rosati__comp_733c9083c893
