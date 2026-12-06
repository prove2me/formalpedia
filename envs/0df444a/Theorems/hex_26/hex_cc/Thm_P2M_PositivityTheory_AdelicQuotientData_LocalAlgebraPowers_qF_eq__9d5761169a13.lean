-- Prove2me | Theorems.hex_26.hex_cc.Thm_P2M_PositivityTheory_AdelicQuotientData_LocalAlgebraPowers_qF_eq__9d5761169a13
-- name    : P2M_PositivityTheory_AdelicQuotientData_LocalAlgebraPowers_qF_eq__9d5761169a13
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:26:54.680422+00:00
-- url     : https://prove2.me/theorems/26cc6bf7-d06c-58d8-8b2d-4ea54f546169
-- title:
--   P2 M Positivity Theory Adelic Quotient Data Local Algebra Powers q F eq  9d5761169a13: P2 M Positivity Theory Adelic Quotient Data Local Algebra Powers q F eq  9d5761169a13
-- statement:
--   The P2 M Positivity Theory Adelic Quotient Data Local Algebra Powers q F eq  9d5761169a13 construction uses the P2 M Positivity Theory Adelic Quotient Data Local Algebra Powers q F eq  9d5761169a13 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LocalAlgebraPowers.lean#L73-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/LocalAlgebraPowers.lean#L73-L73

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_0d.hex_5b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_SatakeEigenvalues
import Definitions.hex_86.hex_63.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_LocalAlgebraPowers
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
open PositivityTheory.AdelicQuotientData.LocalAlgebraPowers
variable {E : Type} [Field E] [NumberField E] {S : Finset (Pl E)}

theorem P2M_PositivityTheory_AdelicQuotientData_LocalAlgebraPowers_qF_eq__9d5761169a13 (w : Off E S) : qF (w.1.adicCompletion E) = nq w := by sorry

alias «PositivityTheory».«AdelicQuotientData».«LocalAlgebraPowers».«qF_eq'» := P2M_PositivityTheory_AdelicQuotientData_LocalAlgebraPowers_qF_eq__9d5761169a13
