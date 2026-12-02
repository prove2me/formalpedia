-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m87ex_last_exit_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T08:22:08.596219+00:00
-- url     : https://prove2.me/submissions/2b7eabd6-5a88-433b-8f98-61246a008e7c

import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The nonnegative rational `r`, embedded in `ℝ≥0`.  Rationals are the countable
detection set for the last exit event. -/
private def qtime (r : ℚ) : ℝ≥0 := ⟨max (r : ℝ) 0, le_max_right _ _⟩

/-- **The last exit event of a measurable right-continuous path is measurable.**

For a path family `X : ℝ≥0 → Ω → ℝ` whose time slices are measurable and whose
sample paths are right-continuous, the event

  `{ω | the path is nonnegative at every time strictly after t}`

is a measurable set of `Ω`, for every `t`.

This event is the last exit event of the path: the last exit time is
`sup {s | X s ω < 0}`, and the path has no negative time after `t` exactly when the
last exit has happened by `t`.  (The platform's `lastNegativeVisit` fixes the
convention `sSup ∅ = ⊤`, so its `{τ⁻ ≤ t}` differs from this event on the paths that
are never negative; the event proved measurable here is the convention-free
statement.)

The proof is the classical one.  The complement of the last exit event is

  `{ω | ∃ s > t, X s ω < 0}`,

an *uncountable* union of measurable events, which a σ-algebra does not close
under.  Right-continuity repairs it: if the path is strictly negative at a time `s`,
it is strictly negative on a whole right-neighbourhood of `s`, and that
neighbourhood contains a rational time.  Hence

  `{ω | ∃ s > t, X s ω < 0} = {ω | ∃ r ∈ ℚ, t < r ∧ X r ω < 0}`,

a *countable* union of measurable events, whose complement is measurable. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hX : HasMeasurableRightContinuousPaths X) :
    MeasurableSet {ω : Ω | ∀ s : ℝ≥0, t < s → 0 ≤ X s ω} := by
  have hmeas : ∀ r : ℝ≥0, Measurable (X r) := hX.1
  have hrc : ∀ (s : ℝ≥0) (ω : Ω) (η : ℝ), 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ≥0,
        (s : ℝ) < (u : ℝ) → (u : ℝ) < (s : ℝ) + δ → |X u ω - X s ω| < η :=
    hX.2
  -- 1. Right-continuity detects negativity at rational times.
  have hkey : ∀ ω : Ω,
      (∃ s : ℝ≥0, t < s ∧ X s ω < 0) ↔
      (∃ r : ℚ, t < qtime r ∧ X (qtime r) ω < 0) := by
    intro ω
    constructor
    · rintro ⟨s, hs, hlt⟩
      have hts : (t : ℝ) < (s : ℝ) := NNReal.coe_lt_coe.mp hs
      have htsle : (t : ℝ) ≤ (s : ℝ) := NNReal.coe_le_coe.mpr hs.le
      have h0t : (0 : ℝ) ≤ (t : ℝ) := NNReal.coe_nonneg t
      have h0s : (0 : ℝ) < (s : ℝ) := lt_of_le_of_lt h0t hts
      have hη : 0 < |X s ω| := abs_pos.mpr (ne_of_lt hlt)
      obtain ⟨δ, hδ, hδ'⟩ := hrc s ω (|X s ω|) hη
      have hsd : (s : ℝ) < (s : ℝ) + δ := lt_add_of_pos_right (s : ℝ) hδ
      obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hsd
      have hrpos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le h0s hr1.le
      have hq : (qtime r : ℝ) = (r : ℝ) := by
        show (max (r : ℝ) 0 : ℝ) = (r : ℝ)
        exact max_eq_left (le_of_lt hrpos)
      have h1 : (s : ℝ) < (qtime r : ℝ) := by rw [hq]; exact hr1
      have h2 : (qtime r : ℝ) < (s : ℝ) + δ := by rw [hq]; exact hr2
      have h3 := (abs_lt.mp (hδ' (qtime r) h1 h2)).2
      rw [abs_of_neg hlt] at h3
      have hnegq : X (qtime r) ω < 0 := by linarith
      have htq : t < qtime r :=
        NNReal.coe_lt_coe.mp (by rw [hq]; exact lt_of_lt_of_le hts hr1.le)
      exact ⟨r, htq, hnegq⟩
    · rintro ⟨r, hr1, hr2⟩
      exact ⟨qtime r, hr1, hr2⟩
  -- 2. The rational detection event is a countable union of measurable events.
  have hneg : MeasurableSet {ω : Ω | ∃ r : ℚ, t < qtime r ∧ X (qtime r) ω < 0} := by
    have heq : {ω : Ω | ∃ r : ℚ, t < qtime r ∧ X (qtime r) ω < 0}
        = Set.iUnion (fun r : ℚ =>
            {ω : Ω | t < qtime r ∧ X (qtime r) ω < 0}) := by
      ext ω
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨r, h1, h2⟩
        exact ⟨r, h1, h2⟩
      · rintro ⟨r, h1, h2⟩
        exact ⟨r, h1, h2⟩
    rw [heq]
    refine MeasurableSet.iUnion fun r => ?_
    have hsplit : {ω : Ω | t < qtime r ∧ X (qtime r) ω < 0}
        = {ω : Ω | X (qtime r) ω < 0} ∩ {ω : Ω | t < qtime r} := by
      ext ω
      show (t < qtime r ∧ X (qtime r) ω < 0) ↔ (X (qtime r) ω < 0 ∧ t < qtime r)
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
    rw [hsplit]
    refine (measurableSet_lt (hmeas (qtime r)) measurable_const).inter ?_
    by_cases h : t < qtime r
    · rw [show {ω : Ω | t < qtime r} = (Set.univ : Set Ω) by
        exact Set.eq_univ_of_forall (fun ω => h)]
      exact MeasurableSet.univ
    · rw [show {ω : Ω | t < qtime r} = (∅ : Set Ω) by
        refine Set.eq_empty_iff_forall_notMem.mpr (fun ω hω => ?_)
        exact h (Set.mem_ofPred_eq.mp hω)]
      exact MeasurableSet.empty
  -- 3. The last exit event is the complement of the rational detection event.
  have hcompl : ({ω : Ω | ∃ r : ℚ, t < qtime r ∧ X (qtime r) ω < 0} : Set Ω).compl
      = {ω : Ω | ∀ s : ℝ≥0, t < s → 0 ≤ X s ω} := by
    ext ω
    constructor
    · intro h
      have hnot : ¬ (∃ r : ℚ, t < qtime r ∧ X (qtime r) ω < 0) := h
      intro s hs
      by_contra hn
      have hneg : X s ω < 0 := lt_of_not_ge hn
      exact hnot ((hkey ω).mp ⟨s, hs, hneg⟩)
    · intro h ⟨r, hr1, hr2⟩
      have hnot : ¬ (∃ s : ℝ≥0, t < s ∧ X s ω < 0) := by
        rintro ⟨s, hs, hneg⟩
        exact (not_le_of_gt hneg) (h s hs)
      exact hnot ⟨qtime r, hr1, hr2⟩
  rw [← hcompl]
  exact hneg.compl
