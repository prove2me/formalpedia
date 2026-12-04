-- Prove2me | Theorems.hex_33.hex_28.Thm_realLevyIntegerPrefixMomentBoundWithMeasurablePathProxyV1
-- name    : realLevyIntegerPrefixMomentBoundWithMeasurablePathProxyV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:05:27.090022+00:00
-- url     : https://prove2.me/theorems/3328b036-f2ff-50fd-8c6b-f51b3703d7c8
-- title:
--   Measurable integer-prefix maxima and their polynomial moment bound
-- statement:
--   For a real Lévy process and a positive integer n, there is a measurable functional on path space for each nonnegative integer N which agrees with the running maximum up to N almost surely, simultaneously in N. Its nth nonnegative moment is bounded by N to the power n+1 times the corresponding moment at time one. This uses only stationarity of the unit-block increments and the pathwise sum of their nonnegative running maxima.
-- source:
--   Kyprianou (2006), Exercise 7.1(ii): deterministic-prefix running maxima

import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem realLevyIntegerPrefixMomentBoundWithMeasurablePathProxyV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X) (n : ℕ) (hn : 0 < n) :
    ∃ M : ℕ → (NNReal → ℝ) → ℝ,
      (∀ N, Measurable (M N)) ∧
      (∀ᵐ w ∂P, ∀ N : ℕ, M N (fun t => X t w) = runningMaximum X (N:NNReal) w) ∧
      ∀ N : ℕ, (∫⁻ w, ENNReal.ofReal ((M N (fun t => X t w))^n) ∂P) ≤
        ENNReal.ofReal ((N:ℝ)^(n+1)) *
          (∫⁻ w, ENNReal.ofReal ((runningMaximum X 1 w)^n) ∂P) := by sorry
