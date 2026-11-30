-- Prove2me | Theorems.hex_24.hex_23.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalLength_proof_7efb016d02f1
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalLength_proof_7efb016d02f1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:57:28.732002+00:00
-- url     : https://prove2.me/theorems/2423c887-a413-54b1-a306-7a53c3813c27
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers Semilocal Length proof 7efb016d02f1: P2 M Ground Theory Heights  Heights Field Numbers Semilocal Length proof 7efb016d02f1
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers Semilocal Length proof 7efb016d02f1 construction uses the P2 M Ground Theory Heights  Heights Field Numbers Semilocal Length proof 7efb016d02f1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PSemilocalLength.lean#L20-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PSemilocalLength.lean#L20-L75

import Mathlib
import Definitions.hex_27.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsSemilocalLengthSum
import Definitions.hex_35.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsFibreRelDim
import Definitions.hex_01.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDivCycleMinimal
import Definitions.hex_78.hex_2b.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsConeLocalLength
import Definitions.hex_52.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivCycleSupport
import Definitions.hex_05.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalLength
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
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
open Classical
set_option synthInstance.maxHeartbeats 400000

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalLength_proof_7efb016d02f1 (h1 : SemilocalLengthSum.Statement.{u})
    (h2 : FibreRelDim.Statement.{u}) (h3 : DivCycleMinimal.Statement.{u})
    (h4 : ConeLocalLength.Statement.{u}) : SemilocalLength.Statement.{u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«SemilocalLength».«proof» := P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalLength_proof_7efb016d02f1
