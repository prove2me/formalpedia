-- Prove2me | Theorems.hex_10.hex_cc.Thm_PositivityTheory_AdelicQuotientData_PKEq1_law_row
-- name    : PositivityTheory.AdelicQuotientData.PKEq1.law_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:37.361027+00:00
-- url     : https://prove2.me/theorems/10cc6315-ae3c-5ac9-b2a6-a6869d8965ed
-- title:
--   PKEq1: law row
-- statement:
--   The PKEq1 construction uses the law row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L253-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/KernelEqualityFirstOf.lean#L253-L265

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_21.hex_db.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_KernelEqualityFirstOf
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
open PositivityTheory.AdelicQuotientData.PKEq1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}
open scoped ValuativeRel
variable {w : Pl E}

theorem PositivityTheory.AdelicQuotientData.PKEq1.law_row (hk : 1 ≤ k) {n κ : GL (Fin k) (w.adicCompletion E)} (hn : n ∈ Iwasawa.unipotent _ k)
    (l : Fin k → ℤ) (c : Fin k) :
    ((n * Iwasawa.torusPow (w.adicCompletion E) k l * κ : GL (Fin k) (w.adicCompletion E)) :
      Matrix (Fin k) (Fin k) (w.adicCompletion E)) ⟨k - 1, by omega⟩ c =
      (GLnLocal.uniformizer (w.adicCompletion E) : w.adicCompletion E) ^ l ⟨k - 1, by omega⟩ * κ.val ⟨k - 1, by omega⟩ c := by sorry
