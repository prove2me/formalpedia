-- Prove2me | solution 1 for Kyprianou.Ch05.delayedOpenHitInfRationalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:32:02.244096+00:00
-- url     : https://prove2.me/submissions/20afe150-4aef-4fd3-9a3a-377dab437b9a

import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_b6.hex_0c.Thm_Kyprianou_Ch03_delayedOpenHitRationalWitnessV1
open MeasureTheory Set Function Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Right continuity and openness imply equality of the infimum over continuous times and the infimum over rational times, by the proved rational strict-sublevel witness theorem. -/
theorem solution
    (f : ℝ≥0 → ℝ) (U : Set ℝ) [DecidablePred (· ∈ U)] (hU : IsOpen U) (a : ℝ≥0)
    (hr : ∀ t, ContinuousWithinAt f (Ici t) t) :
    sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | a ≤ t ∧ f t ∈ U}) =
      ⨅ q : ℚ, if a ≤ Real.toNNReal q ∧ f (Real.toNNReal q) ∈ U
        then (Real.toNNReal q : WithTop ℝ≥0) else ⊤ := by
  classical
  let A := sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | a ≤ t ∧ f t ∈ U})
  let B := ⨅ q : ℚ, if a ≤ Real.toNNReal q ∧ f (Real.toNNReal q) ∈ U
    then (Real.toNNReal q : WithTop ℝ≥0) else ⊤
  change A = B
  apply le_antisymm
  · apply le_iInf
    intro q
    split_ifs with hq
    · exact sInf_le ⟨Real.toNNReal q, hq, rfl⟩
    · exact le_top
  · by_contra hn
    obtain ⟨s, hsA, hsB⟩ := WithTop.lt_iff_exists_coe_btwn.mp (lt_of_not_ge hn)
    obtain ⟨q, hqa, hqs, hqU⟩ :=
      (Kyprianou.Ch03.delayedOpenHitRationalWitnessV1
        (fun t (_ : Unit) => f t) U hU a () hr s).mp hsA
    have hb := iInf_le (fun q : ℚ =>
      if a ≤ Real.toNNReal q ∧ f (Real.toNNReal q) ∈ U
      then (Real.toNNReal q : WithTop ℝ≥0) else ⊤) q
    rw [if_pos ⟨hqa, hqU⟩] at hb
    exact (not_lt_of_ge hb) ((WithTop.coe_lt_coe.mpr hqs).trans hsB)

