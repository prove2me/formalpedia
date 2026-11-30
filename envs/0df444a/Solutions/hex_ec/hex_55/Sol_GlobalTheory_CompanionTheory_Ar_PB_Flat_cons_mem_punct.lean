-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Flat.cons_mem_punct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:18:46.281778+00:00
-- url     : https://prove2.me/submissions/e9765f5e-32ea-4df3-9864-da0bd035a7ba

import Mathlib
import Definitions.hex_28.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PoissonIntegralPuncturedDisc
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_2f.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonReproducesHarmonic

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Flat
namespace GlobalTheory.CompanionTheory.Ar.PB.Flat
theorem _root_.solution {n : ℕ} {R : ℝ} {c : ℂ} {y : Fin n → ℂ} (hc : c ≠ 0 ∧ ‖c‖ < R)
    (hy : y ∈ punct R) : (Fin.cons c y : Fin (n + 1) → ℂ) ∈ punct R := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hc
  · simpa using hy j
end GlobalTheory.CompanionTheory.Ar.PB.Flat
