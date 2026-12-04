-- Prove2me | Theorems.hex_26.hex_96.Thm_GlobalTheory_PELPeriod_linear_eq_zero_of_mem_discrete
-- name    : GlobalTheory.PELPeriod.linear_eq_zero_of_mem_discrete
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:17:35.113573+00:00
-- url     : https://prove2.me/theorems/2696b396-8e5b-5d65-8afc-cd6cb5aa99e2
-- title:
--   PELPeriod: linear eq zero of mem discrete
-- statement:
--   The PELPeriod construction uses the linear eq zero of mem discrete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPeriodsComplexPELObject.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPeriodsComplexPELObject.lean#L23-L27

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ab.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AdjointBaseChange
import Definitions.hex_e3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TwoMulEqOfIsTypeFn
import Definitions.hex_19.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjointStatement
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLatticeUniformisationOfPrimThetaStatement
import Definitions.hex_30.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransportThetaLevelUniformisationCoordinatesStatement
import Definitions.hex_9f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDiagonalCoordinatesOfDeterminantConditionStatement
import Definitions.hex_67.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PeriodLatticeInGenusStatement
import Definitions.hex_b2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PelObjectClassPrimAndIsoClosedStatement
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodsComplexPELObject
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.PELPeriod

theorem GlobalTheory.PELPeriod.linear_eq_zero_of_mem_discrete {g : ℕ} (Λ : Submodule ℤ (Fin g → ℂ)) [DiscreteTopology Λ]
    (F : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)) (h : ∀ z, F z ∈ Λ) (z : Fin g → ℂ) : F z = 0 := by sorry
