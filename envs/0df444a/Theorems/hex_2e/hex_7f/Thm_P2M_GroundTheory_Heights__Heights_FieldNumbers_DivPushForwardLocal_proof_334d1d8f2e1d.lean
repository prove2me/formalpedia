-- Prove2me | Theorems.hex_2e.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForwardLocal_proof_334d1d8f2e1d
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForwardLocal_proof_334d1d8f2e1d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T13:13:38.157622+00:00
-- url     : https://prove2.me/theorems/2e7fbc0e-fbe0-43e7-a4d2-b247c8fe2028
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward Local proof 334d1d8f2e1d: P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward Local proof 334d1d8f2e1d
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward Local proof 334d1d8f2e1d construction uses the P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward Local proof 334d1d8f2e1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PDivPushForwardLocal.lean#L36-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PDivPushForwardLocal.lean#L36-L93

import Mathlib
import Definitions.hex_01.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDivCycleMinimal
import Definitions.hex_78.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsConeLocalLength
import Definitions.hex_a9.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDegZeroLocalRing
import Definitions.hex_1c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsSemilocalFiniteRank
import Definitions.hex_b5.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsSemilocalLength
import Definitions.hex_b6.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KrullDimQuotientEqOneIffEqBot
import Definitions.hex_57.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPushForwardLocal
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForwardLocal_proof_334d1d8f2e1d (h1 : DivCycleMinimal.Statement.{u})
    (h2 : ConeLocalLength.Statement.{u}) (h3 : DegZeroLocalRing.Statement.{u})
    (h4 : SemilocalFiniteRank.Statement.{u}) (h5 : SemilocalLength.Statement.{u}) :
    DivPushForwardLocal.Statement.{u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«DivPushForwardLocal».«proof» := P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForwardLocal_proof_334d1d8f2e1d
