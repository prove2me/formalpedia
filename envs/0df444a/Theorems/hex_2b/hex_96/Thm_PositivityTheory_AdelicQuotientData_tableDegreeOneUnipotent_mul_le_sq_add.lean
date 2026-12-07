-- Prove2me | Theorems.hex_2b.hex_96.Thm_PositivityTheory_AdelicQuotientData_tableDegreeOneUnipotent_mul_le_sq_add
-- name    : PositivityTheory.AdelicQuotientData.tableDegreeOneUnipotent.mul_le_sq_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:41.838808+00:00
-- url     : https://prove2.me/theorems/2b9658c8-d142-56fe-b129-721782ebe7a6
-- title:
--   table Degree One Unipotent: mul le sq add
-- statement:
--   The table Degree One Unipotent construction uses the mul le sq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TableDegreeOneUnipotent.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/TableDegreeOneUnipotent.lean#L17-L24

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_ec.hex_6d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_TableDegreeOneUnipotent
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.jumpWindows PositivityTheory.RgJS
open GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.Spherical
open scoped ENNReal ComplexConjugate
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.AdelicQuotientData
open PositivityTheory.AdelicQuotientData.tableDegreeOneUnipotent

theorem PositivityTheory.AdelicQuotientData.tableDegreeOneUnipotent.mul_le_sq_add (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by sorry
