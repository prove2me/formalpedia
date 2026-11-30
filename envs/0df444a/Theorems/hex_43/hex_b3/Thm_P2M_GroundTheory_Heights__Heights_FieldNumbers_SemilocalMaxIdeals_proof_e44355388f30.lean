-- Prove2me | Theorems.hex_43.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalMaxIdeals_proof_e44355388f30
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalMaxIdeals_proof_e44355388f30
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T13:16:51.58529+00:00
-- url     : https://prove2.me/theorems/43b39d2e-1559-4239-b53c-638bef68b5f9
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers Semilocal Max Ideals proof e44355388f30: P2 M Ground Theory Heights  Heights Field Numbers Semilocal Max Ideals proof e44355388f30
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers Semilocal Max Ideals proof e44355388f30 construction uses the P2 M Ground Theory Heights  Heights Field Numbers Semilocal Max Ideals proof e44355388f30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PSemilocalMaxIdeals.lean#L23-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PSemilocalMaxIdeals.lean#L23-L119

import Mathlib
import Definitions.hex_f1.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsSemilocalMaxIdeals
import Definitions.hex_30.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsFibreFinite
import Definitions.hex_35.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsFibreRelDim
import Definitions.hex_eb.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsFibreNonempty
import Definitions.hex_ed.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDegZeroLocUnits
import Definitions.hex_f4.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDegZeroLocSeparate
import Definitions.hex_8e.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDegZeroLocLocalize
import Definitions.hex_42.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsSemilocalResidueLength
import Definitions.hex_26.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFContracted
import Definitions.hex_79.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PSemilocalMaxIdeals
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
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
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR PFContracted
noncomputable section
universe u
set_option synthInstance.maxHeartbeats 400000

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalMaxIdeals_proof_e44355388f30 (h1 : FibreFinite.Statement.{u}) (h2 : FibreRelDim.Statement.{u})
    (h3 : FibreNonempty.Statement.{u}) (h4 : DegZeroLocUnits.Statement.{u})
    (h5 : DegZeroLocSeparate.Statement.{u}) (h6 : DegZeroLocLocalize.Statement.{u})
    (h7 : SemilocalResidueLength.Statement.{u}) : SemilocalMaxIdeals.Statement.{u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«SemilocalMaxIdeals».«proof» := P2M_GroundTheory_Heights__Heights_FieldNumbers_SemilocalMaxIdeals_proof_e44355388f30
