-- Prove2me | solution 1 for GlobalTheory.T.tendsto_volume_sqrt_sublevel_div_pow_eq_volume_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:24.014796+00:00
-- url     : https://prove2.me/submissions/44216012-2cec-4774-aa5e-2e1f78760f75

import Mathlib
import Definitions.hex_1e.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoVolumeSublevelDivPow
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_c5.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoVolumeSublevelDivPowStatement
import Theorems.hex_3e.hex_5a.Thm_GlobalTheory_tendsto_volume_sublevel_div_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (N : (Fin d → ℝ) → ℝ), ContinuousAt N 0 → N 0 = 0 → (∀ x, ∑ i, x i ^ 2 ≤ N x) → (∀ x, N x ≤ ∑ i, x i ^ 2 + N x ^ 2 / 4) → Filter.Tendsto (fun r : ℝ => volume {x : Fin d → ℝ | Real.sqrt (N x) ≤ r} / ENNReal.ofReal (r ^ d)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))) := by
  first | exact @GlobalTheory.tendsto_volume_sublevel_div_pow | exact GlobalTheory.tendsto_volume_sublevel_div_pow | (intros; apply GlobalTheory.tendsto_volume_sublevel_div_pow <;> assumption)
end _root_.GlobalTheory.T
