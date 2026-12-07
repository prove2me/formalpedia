-- Prove2me | Theorems.hex_21.hex_56.Thm_PositivityTheory_AdelicQuotientData_UnipotentMeasureProperties_lubinTateSeries_eq_of_coeff_one_eq
-- name    : PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.lubinTateSeries_eq_of_coeff_one_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:20.717235+00:00
-- url     : https://prove2.me/theorems/21564f15-1fe1-56f4-9f35-a688405677a8
-- title:
--   Unipotent Measure Properties: lubin Tate Series eq of coeff one eq
-- statement:
--   The Unipotent Measure Properties construction uses the lubin Tate Series eq of coeff one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L156-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/UnipotentMeasureProperties.lean#L156-L165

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
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.UnipotentMeasureProperties.lubinTateSeries_eq_of_coeff_one_eq {j : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) {p p' : GL (Fin k) E} {ξ ξ' : RowT E k j}
    (hp : IsMir (j - 1) p) (hp' : IsMir (j - 1) p') (h : p * gam ξ = p' * gam ξ') : ξ = ξ' ∧ p = p' := by sorry
