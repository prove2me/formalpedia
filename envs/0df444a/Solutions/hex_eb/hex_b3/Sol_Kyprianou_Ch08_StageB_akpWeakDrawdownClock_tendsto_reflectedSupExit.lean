-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.akpWeakDrawdownClock_tendsto_reflectedSupExit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:52:50.017307+00:00
-- url     : https://prove2.me/submissions/a8df537c-e20f-4b8b-a236-ad8261efaad0

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_0a.hex_89.Thm_Kyprianou_Ch08_StageB_akpWeakDrawdownClocks_inf_eq_reflectedSupExit
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.Basic

open Filter Set
open scoped Topology NNReal ENNReal

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- An arbitrary right approximation of the Chapter 8 barrier by AKP barriers
    converges in the extended half-line of stopping times. -/
theorem solution
    {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x a : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hzero : X 0 ω = 0)
    (hbounded : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω})
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => (Avram2004.Exit.tau x 0 X (a + e n) ω : ℝ≥0∞)) atTop
      (nhds (X := ℝ≥0∞) (reflectedSupExit X x a ω)) := by
  let clock (b : ℝ) : ℝ≥0∞ := Avram2004.Exit.tau x 0 X b ω
  have hmono : Monotone clock := by
    intro b c hbc
    change Avram2004.Exit.tau x 0 X b ω ≤ Avram2004.Exit.tau x 0 X c ω
    unfold Avram2004.Exit.tau
    refine le_iInf fun t => le_iInf fun ht => ?_
    refine iInf_le_of_le t (iInf_le _ ?_)
    intro hb
    exact ht ⟨hb.1, hb.2.trans_le hbc⟩
  have ht : Tendsto (fun n => clock (a + e n)) atTop
      (𝓝 (⨅ n : ℕ, clock (a + 1 / ((n : ℝ) + 1)))) := by
    rw [tendsto_order]
    constructor
    · intro b hb
      refine Eventually.of_forall fun n => hb.trans_le ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (he n)
      exact (iInf_le _ k).trans (hmono (add_le_add_right hk.le a))
    · intro b hb
      obtain ⟨k, hk⟩ := iInf_lt_iff.mp hb
      have hpos : 0 < 1 / ((k : ℝ) + 1) := div_pos zero_lt_one (by positivity)
      have hev : ∀ᶠ n in atTop, e n < 1 / ((k : ℝ) + 1) :=
        helim.eventually (Iio_mem_nhds hpos)
      filter_upwards [hev] with n hn
      exact (hmono (add_le_add_right hn.le a)).trans_lt hk
  have heq : (⨅ n : ℕ, clock (a + 1 / ((n : ℝ) + 1))) = reflectedSupExit X x a ω :=
    akpWeakDrawdownClocks_inf_eq_reflectedSupExit X ω x a hx hxa hzero hbounded
      (fun n : ℕ => 1 / ((n : ℝ) + 1))
      (fun n => div_pos zero_lt_one (by positivity))
      (fun _ h => exists_nat_one_div_lt h)
  rwa [heq] at ht


