-- Prove2me | Theorems.hex_2a.hex_a7.Thm_unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1
-- name    : unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:54:10.64676+00:00
-- url     : https://prove2.me/theorems/2aa7a4ab-9ae1-5f09-bb8c-d848365d3d69
-- title:
--   Positive Lévy jump moments control the unit-time supremum
-- statement:
--   For a real Lévy process, if the positive jumps larger than one have a finite nth moment, the nth power of the running supremum over the first unit of time is integrable. No moment assumption on the negative jumps is needed.
-- source:
--   Kyprianou (2006), Exercise 7.1, positive unit-block moment support

import Mathlib
import Theorems.hex_1a.hex_81.Thm_Kyprianou_Ch03_submultiplicativeMomentsIffLargeJumpIntegral
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
import Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
import Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
open Set Filter MeasureTheory ProbabilityTheory Kyprianou.Ch01 Kyprianou.Ch06
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem unitSupremumPowerMomentFromPositiveLargeLevyJumpsV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (n : ℕ) (hn : 0 < n)
    (hBig : (∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂Pi) < ⊤) :
    Integrable (fun w => (runningMaximum X 1 w)^n) P := by
  sorry
