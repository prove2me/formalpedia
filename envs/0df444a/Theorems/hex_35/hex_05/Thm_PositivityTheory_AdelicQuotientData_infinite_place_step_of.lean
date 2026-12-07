-- Prove2me | Theorems.hex_35.hex_05.Thm_PositivityTheory_AdelicQuotientData_infinite_place_step_of
-- name    : PositivityTheory.AdelicQuotientData.infinite_place_step_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:30:47.680256+00:00
-- url     : https://prove2.me/theorems/35057ed9-cfad-5f98-821d-800b53e7cc7a
-- title:
--   Adelic Quotient Data: infinite place step of
-- statement:
--   The Adelic Quotient Data construction uses the infinite place step of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/BlockInfGL.lean#L28-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/BlockInfGL.lean#L28-L149

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_77.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CubicPeriodConstant
import Definitions.hex_59.hex_0d.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_CharacterNondegenerate
import Definitions.hex_b5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalUpperUnipotentAdelicUpperUnipotent
import Definitions.hex_2a.hex_9a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_BlockInfGL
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
open BlockInfGL jumpWindows.CharacterNondegenerate

theorem PositivityTheory.AdelicQuotientData.infinite_place_step_of : jumpWindows.S7 → jumpWindows.MirabolicColumnBlock → jumpWindows.G0 → jumpWindows.G5 → jumpWindows.G5b → P2 → InfinitePlaceStep := by sorry
