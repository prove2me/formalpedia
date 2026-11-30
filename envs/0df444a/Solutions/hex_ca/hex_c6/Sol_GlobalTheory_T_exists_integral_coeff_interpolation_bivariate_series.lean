-- Prove2me | solution 1 for GlobalTheory.T.exists_integral_coeff_interpolation_bivariate_series
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:12:53.549964+00:00
-- url     : https://prove2.me/submissions/b48d8b36-0afa-4ee9-9aaf-db347d30638f

import Mathlib
import Definitions.hex_77.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralCoeffInterpolationBivariateSeries
import Definitions.hex_05.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Jets_PowerSeriesHasSumAt
import Definitions.hex_84.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralCoeffInterpolationBivariateSeriesStatement
import Theorems.hex_16.hex_83.Thm_GlobalTheory_ConvSer_exists_integral_interpolation_two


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
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] (S : Finset K) (H : MvPowerSeries (Fin 2) K), (∀ x ∈ S, ‖x‖ < 1) → Intg H → ∃ c : Fin S.card → Fin S.card → K, (∀ a b, ‖c a b‖ ≤ 1) ∧ ∀ x ∈ S, ∀ y ∈ S, ev H ![x, y] = ∑ a, ∑ b, c a b * x ^ (a : ℕ) * y ^ (b : ℕ) := by
  first | exact @GlobalTheory.ConvSer.exists_integral_interpolation_two | exact GlobalTheory.ConvSer.exists_integral_interpolation_two | (intros; apply GlobalTheory.ConvSer.exists_integral_interpolation_two <;> assumption)
end _root_.GlobalTheory.T
