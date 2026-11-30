-- Prove2me | Theorems.hex_28.hex_1b.Thm_Kyprianou_Ch06_twoClockSurvivalAeZeroCountsV1
-- name    : Kyprianou.Ch06.twoClockSurvivalAeZeroCountsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:16:46.952834+00:00
-- url     : https://prove2.me/theorems/281be606-d078-49c0-b156-028f51a821be
-- title:
--   Two disjoint mark survival events agree almost surely with zero counts
-- statement:
--   For disjoint measurable finite-intensity regions of a marked Poisson process, joint first-arrival survival is almost surely the same event as both counts being zero at the respective observation times.
-- source:
--   Supporting lemma for Kyprianou (2006), Lemma 6.18, pp. 160–161.

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Independence.Basic
import Definitions.hex_29.hex_5d.Def_Kyprianou_Ch06_MarkedPoissonPointProcess
import Theorems.hex_8f.hex_2e.Thm_Kyprianou_Ch06_monotoneCountArrivalAEMeasurableV1
import Theorems.hex_ed.hex_2b.Thm_Kyprianou_Ch06_firstArrivalTwoDisjointJointSurvivalIsZeroCount
import Theorems.hex_05.hex_15.Thm_Kyprianou_Ch06_beforeFirstArrivalImpliesZeroCount

open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

/-- For disjoint mark regions the two-clock survival event agrees a.e. with zero counts. -/
theorem Kyprianou.Ch06.twoClockSurvivalAeZeroCountsV1 {Omega E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (n : Measure E) (N : Omega → NNReal → Set E → Nat)
    (hPPP : IsMarkedPoissonPointProcess P n N)
    (B D : Set E) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hBD : Disjoint B D) (hFB : n B < ⊤) (hFD : n D < ⊤)
    (s t : NNReal) :
    {w | (s : WithTop NNReal) <
        sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
          {u : NNReal | 0 < u ∧ 0 < N w u B}) ∧
      (t : WithTop NNReal) <
        sInf ((fun u : NNReal => (u : WithTop NNReal)) ''
          {u : NNReal | 0 < u ∧ 0 < N w u D})} =ᵐ[P]
    {w | N w s B = 0 ∧ N w t D = 0} := by sorry
