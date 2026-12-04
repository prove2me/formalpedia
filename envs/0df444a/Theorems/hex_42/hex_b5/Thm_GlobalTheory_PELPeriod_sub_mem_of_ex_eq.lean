-- Prove2me | Theorems.hex_42.hex_b5.Thm_GlobalTheory_PELPeriod_sub_mem_of_ex_eq
-- name    : GlobalTheory.PELPeriod.sub_mem_of_ex_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:46:22.306214+00:00
-- url     : https://prove2.me/theorems/42b502d2-10d4-5d39-bfea-bd1190f5c67a
-- title:
--   PELPeriod: sub mem of ex eq
-- statement:
--   The PELPeriod construction uses the sub mem of ex eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPeriodsComplexPELObject.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPeriodsComplexPELObject.lean#L29-L34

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

theorem GlobalTheory.PELPeriod.sub_mem_of_ex_eq {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
    {z w : Fin g → ℂ} (h : u.ex z = u.ex w) : z - w ∈ u.Λ := by sorry
