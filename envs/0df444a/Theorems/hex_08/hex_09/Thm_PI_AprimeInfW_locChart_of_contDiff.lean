-- Prove2me | Theorems.hex_08.hex_09.Thm_PI_AprimeInfW_locChart_of_contDiff
-- name    : PI.AprimeInfW.locChart_of_contDiff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:39:37.533319+00:00
-- url     : https://prove2.me/theorems/08090681-5a5f-5f07-af5d-1006626bd891
-- title:
--   Aprime Inf W: loc Chart of cont Diff
-- statement:
--   The Aprime Inf W construction uses the loc Chart of cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExpCut.lean#L68-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanOrbitMeasures/ExpCut.lean#L68-L88

import Mathlib
import Definitions.hex_2b.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpProdSt
import Definitions.hex_57.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ChartChg
import Definitions.hex_bd.hex_e0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_ExpCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Metric Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Classical

theorem PI.AprimeInfW.locChart_of_contDiff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → E) (hψ : ContDiffAt ℝ 1 ψ 0) (hd : fderiv ℝ ψ 0 = ContinuousLinearMap.id ℝ E) :
    ∃ U ∈ 𝓝 (0 : E), (∀ p ∈ U, HasFDerivWithinAt ψ (fderiv ℝ ψ p) U p) ∧ Set.InjOn ψ U ∧
      ContinuousAt ψ 0 ∧ ContinuousAt (fun p => (fderiv ℝ ψ p).det) 0 ∧ |(fderiv ℝ ψ 0).det| = 1 := by sorry
