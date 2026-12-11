-- Prove2me | Theorems.hex_29.hex_9a.Thm_Kyprianou_Ch02_compensatedSmallJumpStrongAdaptedL2MartingaleV1_clean
-- name    : Kyprianou.Ch02.compensatedSmallJumpStrongAdaptedL2MartingaleV1_clean
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T14:17:20.646762+00:00
-- url     : https://prove2.me/theorems/299a812f-6ed8-5f41-840e-378610f0077b
-- title:
--   Kyprianou.Ch02.compensatedSmallJumpStrongAdaptedL2MartingaleV1 (clean re-publication)
-- statement:
--   Assuming the limit is strongly adapted, transfer the fixed-completed-filtration finite-band L² martingales through the Poisson second moment bound and almost-sure compact-uniform convergence, obtaining the martingale identity and timewise MemLp 2. The strong-adaptation hypothesis rules out the accepted counterexample to the old unconditional transfer.
-- source:
--   Kyprianou (2006), Chapter 2, Theorem 2.10, measurable martingale version correction -- clean re-publication of Kyprianou.Ch02.compensatedSmallJumpStrongAdaptedL2MartingaleV1 (original proof by pageman, submission 03f43655-3d91-44af-8efb-632651a01e9d); the historical rows that carried the four false-as-typed children are not reproduced.

import Definitions.hex_5a.hex_63.Def_Kyprianou_Ch02_CompletedPoissonFiltration
import Mathlib
import Definitions.hex_d0.hex_71.Def_Kyprianou_Ch02_IndependentComponents
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_92.hex_28.Def_KLSModular_LevyStochCalc_Poisson_RandomMeasure
import Definitions.hex_74.hex_2c.Def_KLSModular_LevyStochCalc_Brownian_Construction
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch02
theorem compensatedSmallJumpStrongAdaptedL2MartingaleV1_clean
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (levyMeasure : Measure ℝ) [SigmaFinite levyMeasure]
    (hlevyMeasure : ProbabilityTheory.IsLevyMeasure levyMeasure)
    (N : LevyStochCalc.Poisson.PoissonRandomMeasure.{0, 0, 0} P levyMeasure)
    (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (hℱ : Kyprianou.Ch02.IsCompletedPoissonFiltration P levyMeasure N ℱ)
    (M : ℝ≥0 → Ω → ℝ)
    (hzero : M 0 = fun _ => 0)
    (huniform :
      ∀ T : ℝ≥0, 0 < T →
        ∃ ε : ℕ → ℝ,
          StrictAnti ε ∧
          (∀ n, 0 < ε n ∧ ε n < 1) ∧
          Tendsto ε Filter.atTop (nhds 0) ∧
          (∀ᵐ ω ∂P, ∀ δ : ℝ, 0 < δ →
            ∃ n₀ : ℕ, ∀ n ≥ n₀,
              ∀ t : ℝ≥0, t ≤ T →
                |compensatedSmallJumpBand P levyMeasure N (ε n) t ω -
                    M t ω| < δ))
    (hadapt : MeasureTheory.StronglyAdapted ℱ M)
    (hband : ∀ ε : ℝ, 0 < ε → ε < 1 →
      MeasureTheory.Martingale
        (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε) ℱ P ∧
      ∀ t : ℝ≥0,
        MemLp (Kyprianou.compensatedSmallJumpBand P levyMeasure N ε t) 2 P) :
    MeasureTheory.Martingale M ℱ P ∧
    ∀ t : ℝ≥0, MemLp (M t) 2 P
    := by sorry
end Kyprianou.Ch02
