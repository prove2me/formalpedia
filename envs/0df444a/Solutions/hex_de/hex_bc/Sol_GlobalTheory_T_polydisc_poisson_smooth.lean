-- Prove2me | solution 1 for GlobalTheory.T.polydisc_poisson_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:13.222936+00:00
-- url     : https://prove2.me/submissions/f44f58e2-edb9-4bc6-b024-4127bf70cb09

import Mathlib
import Definitions.hex_94.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmooth
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_7f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmoothStatement
import Theorems.hex_4d.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_PB_Flat_Smooth_contDiffOn_polyPoisson


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (ρ : ℝ) (h : (Fin n → ℂ) → ℝ), 0 < ρ → Continuous (fun θ : Fin n → ℝ => h (torusPt ρ θ)) → ContDiffOn ℝ ∞ (polyPoisson ρ h) (Metric.ball 0 ρ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.contDiffOn_polyPoisson | exact GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.contDiffOn_polyPoisson | (intros; apply GlobalTheory.CompanionTheory.Ar.PB.Flat.Smooth.contDiffOn_polyPoisson <;> assumption)
end _root_.GlobalTheory.T
