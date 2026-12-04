-- Prove2me | Theorems.hex_3a.hex_9c.Thm_GlobalTheory_GenSystem_surjective_thickTrans
-- name    : GlobalTheory.GenSystem.surjective_thickTrans
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:41:24.007473+00:00
-- url     : https://prove2.me/theorems/3a9c6199-2fd7-54bc-a8a6-1718a30f4532
-- title:
--   Gen System: surjective thick Trans
-- statement:
--   The Gen System construction uses the surjective thick Trans property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLbOfGeneratedSystem.lean#L54-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsLbOfGeneratedSystem.lean#L54-L72

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_a2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionPull
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_99.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfVeryAmpleBy
import Definitions.hex_ef.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomEqOfPullSections
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_88.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsHomAlgebraisationOfReductionTowerStatement
import Definitions.hex_e0.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLbOfGeneratedSystem
import Theorems.hex_c6.hex_cf.Thm_GlobalTheory_LBAlg_surjective_thickTrans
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
open GlobalTheory GlobalTheory.GenSystem
variable {X X' X'' Z : Scheme.{0}}

theorem GlobalTheory.GenSystem.surjective_thickTrans (R : Type) [CommRing R] (I : Ideal R) (e : ℕ) : Surjective (thickTrans R I e) := by sorry
