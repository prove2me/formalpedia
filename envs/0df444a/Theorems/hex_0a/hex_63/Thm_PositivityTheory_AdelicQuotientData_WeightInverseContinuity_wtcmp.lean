-- Prove2me | Theorems.hex_0a.hex_63.Thm_PositivityTheory_AdelicQuotientData_WeightInverseContinuity_wtcmp
-- name    : PositivityTheory.AdelicQuotientData.WeightInverseContinuity.wtcmp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:37.8135+00:00
-- url     : https://prove2.me/theorems/0a634957-f8e0-5f46-811a-2ee877f9192e
-- title:
--   Weight Inverse Continuity: wtcmp
-- statement:
--   The Weight Inverse Continuity construction uses the wtcmp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightInverseContinuity.lean#L200-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/WeightInverseContinuity.lean#L200-L252

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_2f.hex_be.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_WeightInverseContinuity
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
open PositivityTheory.AdelicQuotientData.WeightInverseContinuity
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem PositivityTheory.AdelicQuotientData.WeightInverseContinuity.wtcmp (hH0 : H0) (hK1 : K1) (hk : 1 ≤ a) (M : ℕ) : ∃ r0 > 0, ∃ Bw : ℝ, 0 ≤ Bw ∧
    ∀ (F : GA E a → ℂ) (C : ℝ), 0 ≤ C → (∀ h, ‖F h‖ ≤ C * wt M h) →
      ∀ g, ∀ x ∈ Metric.ball (oneL E a) r0, ‖chart F g x‖ ≤ C * Bw * wt M g := by sorry
