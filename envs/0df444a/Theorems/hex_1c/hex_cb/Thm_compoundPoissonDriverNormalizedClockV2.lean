-- Prove2me | Theorems.hex_1c.hex_cb.Thm_compoundPoissonDriverNormalizedClockV2
-- name    : compoundPoissonDriverNormalizedClockV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T16:35:38.758067+00:00
-- url     : https://prove2.me/theorems/1ccb9c9b-00cf-5342-9f06-1569825e1389
-- title:
--   Positive-rate exponential-arrival drivers carry a cofinal normalized jump clock
-- statement:
--   Apply the ordinary strong law to exponential interarrival times. Their finite mean bounds arrival times linearly, so the jump count eventually grows at least linearly in calendar time. At the nth arrival its value is exactly n. Dividing the zero-drift compound-Poisson path by t now factors it into the count/time ratio times the discrete marked average; adjoining the bounded normalized remainder completes the normalized clock.
-- source:
--   Kyprianou (2006), Ch. 7; exponential interarrival strong law

import Definitions.hex_b9.hex_82.Def_Kyprianou_Ch07_EricksonIIDCriteria
import Theorems.hex_38.hex_87.Thm_Kyprianou_Ch01_iidRealMarkStrongLawBridge
import Theorems.hex_ff.hex_69.Thm_ProbabilityTheory_IsCompoundPoissonDriver_iIndepFun_interarrival
import Theorems.hex_55.hex_63.Thm_ProbabilityTheory_IsCompoundPoissonDriver_ae_strictMono_arrival
import Theorems.hex_4f.hex_9b.Thm_ProbabilityTheory_IsCompoundPoissonDriver_ae_tendsto_arrival
import Theorems.hex_fa.hex_91.Thm_ProbabilityTheory_IsCompoundPoissonDriver_ae_interarrival_pos
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic
import Theorems.hex_11.hex_01.Thm_ProbabilityTheory_lt_jumpCount_iff
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Ring
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch07
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem compoundPoissonDriverNormalizedClockV2
    {Xi : Type} [MeasurableSpace Xi] (Q : Measure Xi) [IsProbabilityMeasure Q]
    (tau W : Nat → Xi → Real) (r : NNReal) (F : Measure Real)
    (h : IsCompoundPoissonDriver tau W r F Q) (hr : 0 < r)
    (R : NNReal → Xi → Real)
    (hR : ∀ᵐ w ∂ Q, ∃ K : Real, ∀ᶠ t : NNReal in atTop, |R t w / (t:Real)| ≤ K) :
    ∀ᵐ w ∂ Q, ∃ (N : NNReal → Nat) (T : Nat → NNReal) (g e : NNReal → Real) (c K : Real),
      0<c ∧ Tendsto N atTop atTop ∧ Tendsto T atTop atTop ∧ (∀ n, N (T n) = n) ∧
      (∀ᶠ t in atTop, c ≤ g t) ∧ (∀ᶠ t in atTop, |e t| ≤ K) ∧
      ∀ t : NNReal, (compoundPoisson 0 tau W (t:Real) w + R t w)/(t:Real) =
        g t * iidMarkAverage W (N t) w + e t := by
  sorry
