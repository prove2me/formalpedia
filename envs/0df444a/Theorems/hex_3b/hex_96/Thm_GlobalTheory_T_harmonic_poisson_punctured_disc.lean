-- Prove2me | Theorems.hex_3b.hex_96.Thm_GlobalTheory_T_harmonic_poisson_punctured_disc
-- name    : GlobalTheory.T.harmonic_poisson_punctured_disc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:26:51.895257+00:00
-- url     : https://prove2.me/theorems/3b960d2f-ef59-5f2b-9996-7a4a29f6abe6
-- title:
--   T: harmonic poisson punctured disc
-- statement:
--   The T construction uses the harmonic poisson punctured disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicPoissonPuncturedDiscStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarmonicPoissonPuncturedDiscStatement.lean#L9-L10

import Mathlib
import Definitions.hex_79.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDisc
import Mathlib
import Definitions.hex_9b.hex_1b.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshPoisson
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_a3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicPoissonPuncturedDiscStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.harmonic_poisson_punctured_disc : ∀ (R : ℝ) (f : ℂ → ℝ), 0 < R → R ≤ 1 → InnerProductSpace.HarmonicOnNhd f (Metric.closedBall 0 R \ {0}) → (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R, z ≠ 0 → |f z| ≤ K - ε * Real.log ‖z‖) → ∀ w ∈ Metric.ball (0 : ℂ) R, w ≠ 0 → f w = ReciprocityTheory.AnForm.A.poissonInt f R w := by sorry
