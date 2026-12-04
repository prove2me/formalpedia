-- Prove2me | Theorems.hex_12.hex_89.Thm_closedRegularLevyRationalNonnegativeGermAfterAllStrictRationalPassagesV1
-- name    : closedRegularLevyRationalNonnegativeGermAfterAllStrictRationalPassagesV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:22:27.320172+00:00
-- url     : https://prove2.me/theorems/1289999d-a428-547f-b164-de307a89faae
-- title:
--   A closed-regular Lévy process restarts its nonnegative germ at every strict rational passage
-- statement:
--   For a real Lévy process that is regular for the closed positive half-line, the shifted increments after every finite strict rational-level passage include nonnegative values at arbitrarily small positive rational delays. The assertion holds simultaneously for all rational passage levels on one full-measure set.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5; uses the Chapter 3 strong Markov property

import Theorems.hex_2e.hex_8e.Thm_Kyprianou_Ch03_entranceHit_firstHittingIsStoppingTime_of_isOpen_of_rightCont
import Theorems.hex_52.hex_65.Thm_Kyprianou_Ch06_Bridges_completedNaturalFiltrationForNormalisation
import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Theorems.hex_e6.hex_86.Thm_Kyprianou_Ch06_closedRegularRationalNonnegativeGerm
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Constructions.Pi
import Theorems.hex_19.hex_65.Thm_Kyprianou_Ch03_strongMarkovDeterministicRestrictedPathV1
import Theorems.hex_f4.hex_41.Thm_Kyprianou_Ch03_strongMarkovExtendedRestrictedPathV1
open Set Filter ProbabilityTheory MeasureTheory Kyprianou.Ch03
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem closedRegularLevyRationalNonnegativeGermAfterAllStrictRationalPassagesV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    [P.IsComplete] (X : NNReal → Ω → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hReg : Kyprianou.Ch06.IsRegularFor P X 0 (Ici 0)) :
    ∀ᵐ w ∂P, ∀ c : ℚ,
      let τ := Kyprianou.Ch03.firstHittingTime X (Ioi (c:ℝ)) w
      τ ≠ ⊤ → ∀ d : ℚ, 0 < d →
        ∃ q : ℚ, 0 < q ∧ q < d ∧
          X (τ.untopD 0 + (q:ℝ).toNNReal) w ≥ X (τ.untopD 0) w := by
  sorry
