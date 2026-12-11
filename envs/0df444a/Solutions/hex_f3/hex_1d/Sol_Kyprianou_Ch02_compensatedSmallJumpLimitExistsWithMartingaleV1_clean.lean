-- Prove2me | solution 1 for Kyprianou.Ch02.compensatedSmallJumpLimitExistsWithMartingaleV1_clean
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-11T14:25:03.334645+00:00
-- url     : https://prove2.me/submissions/fde50f9f-adc8-4889-86c9-51a5688a3702

--
-- CLEAN RE-PUBLICATION (campaign round 59, route B6).
-- Original card   : Kyprianou.Ch02.compensatedSmallJumpLimitExistsWithMartingaleV1
-- Original proof   : submission 3d350ed9-9ed6-4f21-8c53-5aa6ac99bf12 by pageman (2026-12-10T03:35:27.291072+00:00)
-- Same statement, same mathematics.  The only change: the historical
-- decomposition rows that carried the false-as-typed children are not
-- reproduced, and every replaced child is referred to by its clean name.
-- Attribution: the proof above is the work of pageman.
--

import Mathlib
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Theorems.hex_62.hex_27.Thm_Kyprianou_Ch02_smallJumpLimitStochasticUniformCoreV1_clean
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
open Kyprianou Kyprianou.Ch02
set_option autoImplicit false

/-!
  Platform proof file for the card
  Kyprianou.Ch02.compensatedSmallJumpLimitExistsWithMartingaleV1
  (326b172f-6c99-459b-9e60-47e0d692bdb4).
  The statement is the platform-stored formal_statement verbatim,
  with the namespace wrapper stripped and the theorem name replaced by
  the platform contract name solution.
-/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure) :
    ∃ (M : ℝ≥0 → Ω → ℝ)
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)),
      (M 0 = fun _ => 0) ∧
      Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ ∧
      MeasureTheory.Martingale M ℱ P ∧
      (∀ t, MemLp (M t) 2 P) ∧
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ)
       := by
  obtain ⟨M, ℱ, hlevy, hcompl, hmart, hmemlp, hunif⟩ :=
    Kyprianou.Ch02.smallJumpLimitStochasticUniformCoreV1_clean P levyMeasure hlevyMeasure N
  exact ⟨M, ℱ, hlevy.start_zero, hcompl, hmart, hmemlp, hunif⟩
