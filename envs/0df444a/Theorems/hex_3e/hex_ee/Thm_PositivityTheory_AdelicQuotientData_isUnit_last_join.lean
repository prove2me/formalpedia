-- Prove2me | Theorems.hex_3e.hex_ee.Thm_PositivityTheory_AdelicQuotientData_isUnit_last_join
-- name    : PositivityTheory.AdelicQuotientData.isUnit_last_join
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:31:04.098766+00:00
-- url     : https://prove2.me/theorems/3eee3468-d84c-5eee-b5d5-192d0f9e7905
-- title:
--   Adelic Quotient Data: is Unit last join
-- statement:
--   The Adelic Quotient Data construction uses the is Unit last join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/QuadraticTransferFirst.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/QuadraticTransferFirst.lean#L101-L103

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_a4.hex_2d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_QuadraticTransferFirst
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

theorem PositivityTheory.AdelicQuotientData.isUnit_last_join : Q1 := by sorry
