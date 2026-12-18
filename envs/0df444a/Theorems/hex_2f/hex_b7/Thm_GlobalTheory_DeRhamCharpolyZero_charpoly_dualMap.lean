-- Prove2me | Theorems.hex_2f.hex_b7.Thm_GlobalTheory_DeRhamCharpolyZero_charpoly_dualMap
-- name    : GlobalTheory.DeRhamCharpolyZero.charpoly_dualMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-17T23:24:11.759881+00:00
-- url     : https://prove2.me/theorems/2fb7c47c-f78a-54b5-8d3f-c06a6a6fe36f
-- title:
--   De Rham Charpoly Zero: charpoly dual Map
-- statement:
--   The De Rham Charpoly Zero construction uses the charpoly dual Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyDeRhamHomologyAbelianVarietyCharZero.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharpolyDeRhamHomologyAbelianVarietyCharZero.lean#L47-L52

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_87.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_AbelianSchemeLaw_SemiAbelianSchemes
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_44.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCharpolyBcMapIff
import Definitions.hex_7b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfIsogenyIntertwines
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_39.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodComparisonHolds
import Definitions.hex_ca.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomomorphismDescendsToAlgebraic
import Definitions.hex_3f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescendsToFinitelyGeneratedSubring
import Definitions.hex_3a.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyHomDescendsAlgClosedCharZero
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_a4.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumsVanishAtPlaces
import Definitions.hex_1a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeparatesOnSmoothOfPair
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_da.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullbackFactor
import Definitions.hex_68.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyDeRhamHomologyAbelianVarietyCharZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct CategoryTheory.Obj
set_option autoImplicit false
open GlobalTheory GlobalTheory.DeRhamCharpolyZero
open GlobalTheory.AV

theorem GlobalTheory.DeRhamCharpolyZero.charpoly_dualMap {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Module.Finite K (Module.Dual K V)] (f : Module.End K V) : (f.dualMap).charpoly = f.charpoly := by sorry
