-- Prove2me | Theorems.hex_10.hex_ba.Thm_GlobalTheory_T_bounded_psh_correction_locally_smooth
-- name    : GlobalTheory.T.bounded_psh_correction_locally_smooth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:18.784799+00:00
-- url     : https://prove2.me/theorems/10ba4841-fac5-4139-8c9e-365af1ca6e69
-- title:
--   T: bounded psh correction locally smooth
-- statement:
--   The T construction uses the bounded psh correction locally smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BoundedPshCorrectionLocallySmoothStatement.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BoundedPshCorrectionLocallySmoothStatement.lean#L15-L16

import Mathlib
import Definitions.hex_2f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BoundedPshCorrectionLocallySmooth
import Definitions.hex_33.hex_76.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonReproducesHarmonicStatement
import Definitions.hex_7f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmoothStatement
import Definitions.hex_b4.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DenseCoordinateTorusStatement
import Definitions.hex_c6.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviFlatSeparatelyHarmonicStatement
import Definitions.hex_60.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SncBoundaryCoordinateChartStatement
import Definitions.hex_a1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SectionBoundaryClosedAndCodenseStatement
import Definitions.hex_28.hex_98.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothInCompatibleChartStatement
import Definitions.hex_14.hex_22.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SmoothOnOfChartCompositionStatement
import Definitions.hex_23.hex_58.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LeviZeroInCompatibleChartStatement
import Definitions.hex_5a.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BoundedPshCorrectionLocallySmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bounded_psh_correction_locally_smooth : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X) (s : X → X → ℂ) (nb : ℕ) (m : Fin nb → ℕ) (W : Fin nb → Set X), IsSection A L s → IsSNC A L s m W → ∀ (th : LocPot X) (u : X → ℝ) (M : ℝ), IsPotential A th → A.SmoothOn (bdry s)ᶜ u → IsPshOn A (bdry s)ᶜ (th + LocPot.ofFun u) → IsPshOn A (bdry s)ᶜ ((th + LocPot.ofFun u).rsmul (-1)) → (∀ y ∉ bdry s, |u y| ≤ M) → ∀ x, ∃ (N : Set X) (E : X → ℝ), IsOpen N ∧ x ∈ N ∧ A.SmoothOn N E ∧ ∀ y ∈ N, y ∉ bdry s → E y = u y := by sorry
