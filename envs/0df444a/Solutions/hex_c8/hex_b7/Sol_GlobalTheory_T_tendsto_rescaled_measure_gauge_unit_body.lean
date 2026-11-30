-- Prove2me | solution 1 for GlobalTheory.T.tendsto_rescaled_measure_gauge_unit_body
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:16:48.582049+00:00
-- url     : https://prove2.me/submissions/1a6681be-baf5-4943-a877-0851adc2b668

import Mathlib
import Definitions.hex_6c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledMeasureGaugeUnitBody
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_4e.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoRescaledMeasureGaugeUnitBodyStatement
import Theorems.hex_fe.hex_5a.Thm_GlobalTheory_IwConst_VagBody_tendsto_body


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (α V : Type) [MeasurableSpace α] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (μ : Measure α) [IsFiniteMeasure μ] (c : α → V) (lam : Measure V) [lam.IsAddHaarMeasure] (d : ℕ) (ρ : V → ℝ), Measurable c → Continuous ρ → (∀ v, 0 ≤ ρ v) → (∀ (s : ℝ), 0 ≤ s → ∀ v, ρ (s • v) = s * ρ v) → (∀ v, ρ v = 0 → v = 0) → Vag μ c lam d → Filter.Tendsto (fun r : ℝ => μ {g | ρ (c g) ≤ r} / ENNReal.ofReal (r ^ d)) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (lam {v | ρ v ≤ 1})) := by
  first | exact @GlobalTheory.IwConst.VagBody.tendsto_body | exact GlobalTheory.IwConst.VagBody.tendsto_body | (intros; apply GlobalTheory.IwConst.VagBody.tendsto_body <;> assumption)
end _root_.GlobalTheory.T
