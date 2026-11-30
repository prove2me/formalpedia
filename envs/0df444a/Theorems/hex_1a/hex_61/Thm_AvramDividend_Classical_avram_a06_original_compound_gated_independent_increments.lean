-- Prove2me | Theorems.hex_1a.hex_61.Thm_AvramDividend_Classical_avram_a06_original_compound_gated_independent_increments
-- name    : AvramDividend.Classical.avram_a06_original_compound_gated_independent_increments
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-10T23:41:49.259629+00:00
-- url     : https://prove2.me/theorems/1a616fef-ecd2-4264-bc49-10a4cc24a488
-- title:
--   Original marked compound-Poisson full-measure gate has independent increments
-- statement:
--   Prove independent increment laws on the original marked-compound-Poisson probability space. The measurable full-measure gate makes only a null-set modification. This is an indispensable component of the full IsLevyProcess certificate.
-- source:
--   A06 corrected original-space source, genuine stochastic increment laws.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_b8.hex_7a.Def_levy_foundations_isCompoundPoissonDriver
import Definitions.hex_6c.hex_2f.Def_levy_foundations_compoundPoisson
import Definitions.hex_ea.hex_eb.Def_LeanLevy_Processes_StochasticProcess
open MeasureTheory Set ProbabilityTheory AvramDividend.Classical Filter
open scoped NNReal ENNReal
noncomputable section

theorem AvramDividend.Classical.avram_a06_original_compound_gated_independent_increments
    (P : Measure ((ℕ → ℝ) × (ℕ → ℝ)))
    [IsProbabilityMeasure P]
    (τ Y : ℕ → ((ℕ → ℝ) × (ℕ → ℝ)) → ℝ)
    (hd : LevyFoundations.IsCompoundPoissonDriver τ Y (1 : ℝ≥0)
      ((volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 0)) P)
    (G : Set ((ℕ → ℝ) × (ℕ → ℝ)))
    [DecidablePred (fun ω => ω ∈ G)]
    (hGmeas : MeasurableSet G) (hGae : ∀ᵐ ω ∂P, ω ∈ G) :
    HasIndependentIncrements
      (fun (t : ℝ≥0) ω =>
        if ω ∈ G then LevyFoundations.compoundPoisson (1 : ℝ) τ Y (t : ℝ) ω
        else (0 : ℝ)) P := by sorry
