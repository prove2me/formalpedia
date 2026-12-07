-- Prove2me | Theorems.hex_30.hex_02.Thm_PositivityTheory_AdelicQuotientData_SeparatedThetaSum_ht_le
-- name    : PositivityTheory.AdelicQuotientData.SeparatedThetaSum.ht_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:29:49.999347+00:00
-- url     : https://prove2.me/theorems/30025e50-fe7a-54ba-9fe1-26d81bda2352
-- title:
--   Separated Theta Sum: ht le
-- statement:
--   The Separated Theta Sum construction uses the ht le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SeparatedThetaSum.lean#L81-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/JacquetShalikaRigidity/SeparatedThetaSum.lean#L81-L107

import Definitions.hex_d7.hex_2f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_ColumnConjugationMeasure
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_1e.hex_fc.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SepSum
import Definitions.hex_a1.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_SeparatedThetaSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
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
open PositivityTheory.AdelicQuotientData.SeparatedThetaSum
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {k : ℕ}

theorem PositivityTheory.AdelicQuotientData.SeparatedThetaSum.ht_le (C : Set (Fin k → Af E)) (hC : IsCompact C) : ∃ B : ℝ, 0 < B ∧ ∀ (g : GA E k) (ξ : Fin k → E), ξ ≠ 0 →
    (fun i => pFin E (((fun i => algebraMap E (Ad E) (ξ i)) ᵥ* g.val) i)) ∈ C →
      height g ξ ≤ B * ‖fun i => pInf E (((fun i => algebraMap E (Ad E) (ξ i)) ᵥ* g.val) i)‖ ^
        (∑ w : InfinitePlace E, w.mult) := by sorry
