-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.neverNegative_iff_densePositiveV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:05:11.152594+00:00
-- url     : https://prove2.me/submissions/3e5feb0b-08ae-4837-a244-adaf88bf4d98

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_43.hex_69.Thm_Kyprianou_Ch08_StageB_strictUpperCrossingDetectedOnDenseTimesV1
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Process.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

theorem solution {Ω : Type*}
    (X : ℝ≥0 → Ω → ℝ) (x : ℝ) (w : Ω) (S : Set ℝ≥0) (hS : Dense S)
    (hr : ∀ t, ContinuousWithinAt (fun u => X u w) (Ici t) t) :
    NeverNegative X x w ↔ ∀ j : {u : S // 0 < u.1}, 0 ≤ x + X j.1.1 w := by
  constructor
  · intro h j
    exact h j.1.1 j.2
  · intro h t ht
    by_contra hn
    have hbad : x < -(X t w) := by linarith
    have hRight (t : ℝ≥0) : ContinuousWithinAt (fun u : ℝ≥0 => -(X u w)) (Ici t) t :=
      (hr t).neg
    have hInf : tauPlus (fun u (_ : Unit) => -(X u w)) x () ≠ ⊤ := by
      have hMem : (t : WithTop ℝ≥0) ∈ {r : WithTop ℝ≥0 | ∃ u : ℝ≥0,
          0 < u ∧ (u : WithTop ℝ≥0) = r ∧ x < -(X u w)} := ⟨t,ht,rfl,hbad⟩
      exact ne_of_lt ((sInf_le hMem).trans_lt (WithTop.coe_lt_top t))
    obtain ⟨j,hj⟩ :=
      (strictUpperCrossingDetectedOnDenseTimesV1 (fun u => -(X u w)) hRight S hS x).2.mp hInf
    have hh := h j
    linarith
