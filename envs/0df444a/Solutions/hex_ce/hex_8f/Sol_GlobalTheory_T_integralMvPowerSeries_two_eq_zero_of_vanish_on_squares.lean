-- Prove2me | solution 1 for GlobalTheory.T.integralMvPowerSeries_two_eq_zero_of_vanish_on_squares
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:22:15.455874+00:00
-- url     : https://prove2.me/submissions/817b7935-edc8-4357-8b9b-c08667633632

import Mathlib
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquares
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_9e.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IntegralMvPowerSeriesTwoEqZeroOfVanishOnSquaresStatement
import Theorems.hex_36.hex_d0.Thm_GlobalTheory_ConvSer_eq_zero_of_ev_vanish


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ConvSer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (G : ℕ → Finset K) (r : ℝ), 0 < r → r ≤ 1 → Monotone G → (∀ n, ∀ x ∈ G n, r ≤ ‖x‖ ∧ ‖x‖ < 1) → Filter.Tendsto (fun n => ∏ x ∈ G n, ‖x‖) Filter.atTop (nhds 0) → ∀ H : MvPowerSeries (Fin 2) K, Intg H → (∀ n, ∀ x ∈ G n, ∀ y ∈ G n, ev H ![x, y] = 0) → H = 0 := by
  first | exact @GlobalTheory.ConvSer.eq_zero_of_ev_vanish | exact GlobalTheory.ConvSer.eq_zero_of_ev_vanish | (intros; apply GlobalTheory.ConvSer.eq_zero_of_ev_vanish <;> assumption)
end _root_.GlobalTheory.T
