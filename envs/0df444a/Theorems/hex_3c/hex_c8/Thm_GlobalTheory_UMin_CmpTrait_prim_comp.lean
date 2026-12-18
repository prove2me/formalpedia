-- Prove2me | Theorems.hex_3c.hex_c8.Thm_GlobalTheory_UMin_CmpTrait_prim_comp
-- name    : GlobalTheory.UMin.CmpTrait.prim_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:11:11.670747+00:00
-- url     : https://prove2.me/theorems/3cc84115-3304-5654-8321-5f14eee4df78
-- title:
--   Cmp Trait: prim comp
-- statement:
--   The Cmp Trait construction uses the prim comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsTwoLevelsSameScaleAtTrait.lean#L120-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsTwoLevelsSameScaleAtTrait.lean#L120-L124

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_bd.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsPrimitiveAtUniformisedTraitStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosedStatement
import Definitions.hex_07.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaConstantsTwoLevelsMoveCartesianStatement
import Definitions.hex_95.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantListsUniqueUpToPermScalarStatement
import Definitions.hex_29.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitThroughModuliGenericPointStatement
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTripleFibrePrincipallyPolarisedDimensioStatement
import Definitions.hex_a2.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreIffOfGrpPullbackStatement
import Definitions.hex_45.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAt
import Definitions.hex_50.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniversalSectionBasisPolarisedFibre
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraits
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_e5.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSabCancel
import Definitions.hex_a6.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenOfRangeGenericSubset
import Definitions.hex_11.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTwoLevelsSameScaleAtTrait
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.CmpTrait

theorem GlobalTheory.UMin.CmpTrait.prim_comp {V K : Type} [CommRing V] [Field K] {i : V →+* K} {J J' : Type} {c : J → K} (h : Prim i c)
    (s : J' → J) (hs : Function.Surjective s) : Prim i (c ∘ s) := by sorry
