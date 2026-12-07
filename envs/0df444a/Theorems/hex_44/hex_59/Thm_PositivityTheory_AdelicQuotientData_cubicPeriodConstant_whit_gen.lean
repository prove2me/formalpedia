-- Prove2me | Theorems.hex_44.hex_59.Thm_PositivityTheory_AdelicQuotientData_cubicPeriodConstant_whit_gen
-- name    : PositivityTheory.AdelicQuotientData.cubicPeriodConstant.whit_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:30:09.040383+00:00
-- url     : https://prove2.me/theorems/4459babc-5b55-5f8c-9c63-5838b28886c0
-- title:
--   cubic Period Constant: whit gen
-- statement:
--   The cubic Period Constant construction uses the whit gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CubicPeriodConstant.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/CubicPeriodConstant.lean#L66-L70

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_77.hex_21.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_CubicPeriodConstant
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
open PositivityTheory.AdelicQuotientData.cubicPeriodConstant
variable {E : Type} [Field E] [NumberField E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.cubicPeriodConstant.whit_gen (ψ : AddChar (Ad E) ℂ) (g g' : GA E k) : ∀ (m : ℕ) (f f' : GA E k → ℂ) (c : ℂ),
    (∀ u, UU 0 u → f (u * g) = c * f' (u * g')) →
      ∀ u, UU 0 u → whit ψ m f (u * g) = c * whit ψ m f' (u * g')
  := by sorry
