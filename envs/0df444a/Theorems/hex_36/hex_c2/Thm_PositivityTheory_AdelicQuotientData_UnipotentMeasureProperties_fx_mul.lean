-- Prove2me | Theorems.hex_36.hex_c2.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_fx_mul
-- name    : PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.fx_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:09:02.188972+00:00
-- url     : https://prove2.me/theorems/36c24f70-3a1e-5af8-a906-c717dffd2fce
-- title:
--   Unipotent Measure Properties: fx mul
-- statement:
--   The Unipotent Measure Properties construction uses the fx mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L21-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L21-L33

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_49.hex_9b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_UnipotentMeasureProperties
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
open PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties
variable {R : Type} [CommRing R] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.fx_mul {P Q : Fin k → Prop} {γ γ' : GL (Fin k) R} (h : Fx P Q γ) (h' : Fx P Q γ') :
    Fx P Q (γ * γ') := by sorry
