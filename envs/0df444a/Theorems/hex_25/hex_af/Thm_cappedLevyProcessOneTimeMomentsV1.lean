-- Prove2me | Theorems.hex_25.hex_af.Thm_cappedLevyProcessOneTimeMomentsV1
-- name    : cappedLevyProcessOneTimeMomentsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T18:48:36.334616+00:00
-- url     : https://prove2.me/theorems/25afa1b1-b28c-5273-9287-425dd43d78d1
-- title:
--   Fixed-time power moments after capping negative Lévy jumps
-- statement:
--   If the positive jumps larger than one have finite nth moment, capping negative jumps at any positive threshold makes the nth power of the resulting Lévy process integrable at every positive deterministic time.
-- source:
--   Kyprianou (2006), Exercise 7.1(i), fixed-time marginal

import Mathlib
import Theorems.hex_1a.hex_81.Thm_Kyprianou_Ch03_submultiplicativeMomentsIffLargeJumpIntegral
import Theorems.hex_56.hex_c9.Thm_Kyprianou_Ch06_Bridges_tripletToPublished
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch01 Kyprianou.Ch06
open scoped ENNReal NNReal
set_option autoImplicit false

theorem cappedLevyProcessOneTimeMomentsV1
    {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (XK : ℝ → NNReal → Omega → ℝ) (Pi : Measure ℝ) (sigma2 : NNReal)
    (PiK : ℝ → Measure ℝ) (bK : ℝ → ℝ) (n : ℕ)
    (hPos : (∫⁻ x in Ioi 1, ENNReal.ofReal (x ^ n) ∂Pi) < ⊤)
    (hCap : ∀ K : ℝ, 0 < K → ∀ B : Set ℝ, MeasurableSet B →
      PiK K B = Pi (B ∩ Ioi (-K)) + (B.indicator (fun _ : ℝ => Pi (Iic (-K))) (-K)))
    (hXK : ∀ K : ℝ, 0 < K → IsRealLevyProcess P (XK K) ∧
      IsLevyKhintchineTriplet P (XK K) (bK K) sigma2 (PiK K)) :
    ∀ K : ℝ, 0 < K → ∀ t : NNReal, 0 < t →
      Integrable (fun w => XK K t w ^ n) P := by
  sorry
