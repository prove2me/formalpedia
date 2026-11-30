-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.finiteRecordJointEvent
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:50:19.379699+00:00
-- url     : https://prove2.me/submissions/9b9f1f87-5708-427e-b3b5-d597d45f11e6

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_4a.hex_b4.Thm_Kyprianou_Ch05_WorkerG_finiteRecordCrossingGeometry
import Theorems.hex_7e.hex_ea.Thm_Kyprianou_Ch05_WorkerG_finiteRecordPassageHasCell

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch05

theorem solution
    {Ω : Type} (Y : NNReal → Ω → ℝ) (w : Ω)
    (T : ℕ → NNReal) (S : ℕ → ℝ) (N : ℕ) (x : ℝ) (hx : 0 < x)
    (hS0 : S 0 = 0) (hS : ∀ k, Y (T k) w = S k)
    (hT : ∀ n < N, T n < T (n+1))
    (hBefore : ∀ n < N, ∀ t, t < T (n+1) → Y t w ≤ S n)
    (hMax : ∀ t, Y t w ≤ S N)
    (A B : Set ℝ) :
    (PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B) ↔
    ∃ n : ℕ, n < N ∧ S n ≤ x ∧ x < S (n+1) ∧
      S (n+1)-x ∈ A ∧ x-S n ∈ B := by
  constructor
  · rintro ⟨hf, ha, hb⟩
    obtain ⟨n, hn, hlo, hhi⟩ := Kyprianou.Ch05.WorkerG.finiteRecordPassageHasCell Y w S N x hx hS0 hMax hf
    obtain ⟨_, _, hov, hsup⟩ :=
      Kyprianou.Ch05.WorkerG.finiteRecordCrossingGeometry Y w T S n x (hT n hn) hS (hBefore n hn) hlo hhi
    exact ⟨n, hn, hlo, hhi, hov ▸ ha, by rwa [hsup] at hb⟩
  · rintro ⟨n, hn, hlo, hhi, ha, hb⟩
    obtain ⟨hf, _, hov, hsup⟩ :=
      Kyprianou.Ch05.WorkerG.finiteRecordCrossingGeometry Y w T S n x (hT n hn) hS (hBefore n hn) hlo hhi
    exact ⟨hf, hov.symm ▸ ha, by rwa [hsup]⟩
