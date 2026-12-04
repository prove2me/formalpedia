-- Prove2me | Theorems.hex_07.hex_37.Thm_levyBoundedUltimateSupremumPowerFromPositiveLevyJumpsV1
-- name    : levyBoundedUltimateSupremumPowerFromPositiveLevyJumpsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:33:55.273068+00:00
-- url     : https://prove2.me/theorems/07377722-04e0-5fc7-94f9-78d9247d3e40
-- title:
--   Finite ultimate Lévy supremum has one lower moment than the positive large jumps
-- statement:
--   Let X be a real Lévy process whose all-time supremum is finite almost surely. If its positive jumps larger than one have finite kth moment, for k at least two, the all-time supremum has finite (k−1)st moment. No moment assumption on the negative jumps is needed.
-- source:
--   Kyprianou (2006), Exercise 7.1(iii)

import Mathlib
import Theorems.hex_5f.hex_c5.Thm_Kyprianou_Ch07_Bridges_strictExtendedMeanDrift
import Theorems.hex_53.hex_9b.Thm_Kyprianou_Ch07_Bridges_finiteZeroMeanLevyOscillates
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_40.hex_2e.Thm_Kyprianou_Ch06_Bridges_chapterSixRawNaturalRestrictedShiftLawV2
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_4d.hex_43.Thm_AvramDividend_Classical_avram_ws01e_b_dense_prefix_toReal_eq_genuine_sup
import Theorems.hex_74.hex_4f.Thm_Kyprianou_Ch07_Bridges_unitResidualUniformHalf
import Theorems.hex_8c.hex_df.Thm_Kyprianou_Ch07_Bridges_countableGridLipschitzMaximalTail
import Theorems.hex_e9.hex_28.Thm_Kyprianou_Ch07_Bridges_integrableOfHalfTailBound
import Theorems.hex_1a.hex_1e.Thm_Kyprianou_Ch06_Bridges_randomMaximumAEMeasurableAllTimesV2
import Theorems.hex_1a.hex_81.Thm_Kyprianou_Ch03_submultiplicativeMomentsIffLargeJumpIntegral
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Theorems.hex_06.hex_14.Thm_Kyprianou_Ch06_Bridges_finiteCylindersImplyPathIndependence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Probability.IdentDistrib
open MeasureTheory Filter Set Finset ProbabilityTheory Kyprianou.Ch01 Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem levyBoundedUltimateSupremumPowerFromPositiveLevyJumpsV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (b : ℝ) (sigma2 : NNReal) (Pi : Measure ℝ)
    (hX : IsRealLevyProcess P X) (hT : IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hBounded : ∀ᵐ w ∂P, ∃ M : ℝ, ∀ t : NNReal, X t w ≤ M)
    (k : ℕ) (hk : 2 ≤ k)
    (hBig : (∫⁻ x in Ioi 1, ENNReal.ofReal (x^k) ∂Pi) < ⊤) :
    Integrable (fun w => (sSup {y : ℝ | ∃ t : NNReal, y = X t w})^(k-1)) P := by
  sorry
