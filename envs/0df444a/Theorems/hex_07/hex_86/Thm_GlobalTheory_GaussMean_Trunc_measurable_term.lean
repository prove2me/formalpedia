-- Prove2me | Theorems.hex_07.hex_86.Thm_GlobalTheory_GaussMean_Trunc_measurable_term
-- name    : GlobalTheory.GaussMean.Trunc.measurable_term
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:41:07.046063+00:00
-- url     : https://prove2.me/theorems/0786ddc7-d208-5b29-81e1-dd47bfbbede2
-- title:
--   Trunc: measurable term
-- statement:
--   The Trunc construction uses the measurable term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L76-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsTruncatedGaussiansWithDensities.lean#L76-L79

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_ef.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsTruncatedGaussiansWithDensities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.Trunc
open GlobalTheory.GaussMean.Density
variable {g : ℝ → ℝ} (hc : Continuous g) (h0 : ∀ r, 0 ≤ g r) (h1 : ∀ r, g r ≤ Real.exp (-r))
include hc

theorem GlobalTheory.GaussMean.Trunc.measurable_term {n : ℕ} (ε : Fin n → Bool) (s : Bool) (t : ℝ) : Measurable fun y : Fin n → ℂ =>
    prodFun g y * (Set.Ioi (0 : ℝ)).indicator g (sgn ℝ s * (t - qEps ε y)) := by sorry
