-- Prove2me | Theorems.hex_41.hex_fd.Thm_GlobalTheory_UU_exists_degData_fe_one
-- name    : GlobalTheory.UU.exists_degData_fe_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:14.623693+00:00
-- url     : https://prove2.me/theorems/41fd0a6a-8aa5-5b25-a536-c92873487e6b
-- title:
--   UU: exists deg Data fe one
-- statement:
--   The UU construction uses the exists deg Data fe one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsDegenerationDataFunctionalEquationDegreeOn.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsDegenerationDataFunctionalEquationDegreeOn.lean#L27-L42

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_bc.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PsiScal
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_1d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenPsiOfThetaExpansionPsiRelationStatement
import Definitions.hex_8d.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaExpansionFunctionalEquationDegreeOneStatement
import Definitions.hex_87.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPsiThetaExpansionPsiRelationStatement
import Definitions.hex_50.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaSectionSupportEqUnivStatement
import Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_BimultiplicativeTauOfThetaExpansionPsiRelationStatement
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiTendstoZeroStatement
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntegralThetaSectionWithExpansionStatement
import Definitions.hex_f3.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPreUSetPsi
import Definitions.hex_82.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiInMaximalIdealOfNeZero
import Definitions.hex_e8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataFunctionalEquationDegreeOn
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory GlobalTheory.UU

theorem GlobalTheory.UU.exists_degData_fe_one : Laws → Laws2 → (AllPre fun {V} _ _ _ {D} {A} {G} _ _ U => ∃ (D' : DegData V (IsLocalRing.maximalIdeal V)) (U' : PreU (IsLocalRing.maximalIdeal V) D'.toPre A G), U'.P = U.P ∧ U'.gen = U.gen ∧ U'.FE (Kbar V) 1) := by sorry
