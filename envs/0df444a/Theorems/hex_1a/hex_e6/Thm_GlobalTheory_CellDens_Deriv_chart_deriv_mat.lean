-- Prove2me | Theorems.hex_1a.hex_e6.Thm_GlobalTheory_CellDens_Deriv_chart_deriv_mat
-- name    : GlobalTheory.CellDens.Deriv.chart_deriv_mat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:41:07.86455+00:00
-- url     : https://prove2.me/theorems/1ae66099-ac8a-5781-a50f-beeefc37eeb7
-- title:
--   Deriv: chart deriv mat
-- statement:
--   The Deriv construction uses the chart deriv mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L137-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/BigCellExponentialChartStrictDifferentiableSumma.lean#L137-L160

import Mathlib
import Definitions.hex_13.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Dchart
import Definitions.hex_0a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BigCellExponentialChartStrictDifferentiableSumma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.CellDens
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CellDens GlobalTheory.CellDens.Deriv
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.CellDens.Deriv.chart_deriv_mat (k r : ℕ) :
    ∃ D : EE k r →L[ℝ] Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ,
      HasStrictFDerivAt (chart k r) D 0 ∧ ∀ v, D v = dchart k r v := by sorry
