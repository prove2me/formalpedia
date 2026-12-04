-- Prove2me | Theorems.hex_0e.hex_7e.Thm_GlobalTheory_EndAlg_isUnit_gs_iff
-- name    : GlobalTheory.EndAlg.isUnit_gs_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:18:16.959416+00:00
-- url     : https://prove2.me/theorems/0e7ea198-fadc-5607-909f-b1cf9d2f4a1a
-- title:
--   End Alg: is Unit gs iff
-- statement:
--   The End Alg construction uses the is Unit gs iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsEndomorphismAlgebraisingThickenings.lean#L56-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsEndomorphismAlgebraisingThickenings.lean#L56-L61

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_09.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionArithmetic
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_15.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsProperOfIsProjBy
import Definitions.hex_2c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_OpenEqTopOfContainsSpecialPartUniversallyClosedStatement
import Definitions.hex_01.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomogeneousFormSectionsEqZeroOfThickeningsStatement
import Definitions.hex_5e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsMorphismToProjectiveOfRankOneSectionsStatement
import Definitions.hex_a1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionLinearCombinationOfCompatibleThickeStatement
import Definitions.hex_7a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompatibleGeneratingSectionsAllThickeningsStatement
import Definitions.hex_f5.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEndomorphismAlgebraisingThickenings
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_2c.hex_ff.Thm_GlobalTheory_AmpleSpan_isUnit_gs_iff
import Theorems.hex_47.hex_b3.Thm_GlobalTheory_LBGerm_isUnit_gs_iff
import Theorems.hex_56.hex_32.Thm_GlobalTheory_LinDescent_isUnit_gs_iff
import Theorems.hex_b6.hex_5b.Thm_GlobalTheory_SecPullIso_isUnit_gs_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.EndAlg
variable {X X' : Scheme.{0}} {κ : Type}

theorem GlobalTheory.EndAlg.isUnit_gs_iff (r : X' ⟶ X) (z : X') (U : X.Opens) (h : r z ∈ U) (a : Γ(X, U)) :
    IsUnit (gs r z U a) ↔ r z ∈ X.basicOpen a := by sorry
