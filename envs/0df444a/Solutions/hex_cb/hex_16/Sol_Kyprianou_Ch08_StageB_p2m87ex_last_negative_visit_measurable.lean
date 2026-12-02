-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m87ex_last_negative_visit_measurable
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-01T11:21:11.628712+00:00
-- url     : https://prove2.me/submissions/e0b77698-6d86-4e82-90cd-3496508762c9

import Definitions.hex_0f.hex_5d.Def_Kyprianou_Ch08_MeasurablePaths
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The nonnegative rational `r`, embedded in `ℝ≥0`.  Rationals are the countable
detection set for the last exit event. -/
private def qtime (r : ℚ) : ℝ≥0 := ⟨max (r : ℝ) 0, le_max_right _ _⟩

/-- **The platform's own last exit event is a measurable set of the sample space.**

For a path family `X : ℝ≥0 → Ω → ℝ` whose time slices are measurable and whose
sample paths are right-continuous, the event

  `{ω | lastNegativeVisit X ω ≤ t}`

— the event that the platform's `lastNegativeVisit` has happened by time `t` — is a
measurable set of `Ω`, for every `t ≥ 0`.

`lastNegativeVisit X ω` is the supremum, in `WithTop ℝ≥0`, of the set of *strictly
positive* times at which the path is strictly negative.  The platform's convention for
the empty set is `sSup ∅ = ⊥ = 0`: a path that is never negative at a positive time has
last exit time `0`, not `∞`.  (The platform's own proved node
`p2m810_no_downcrossing_last_exit_zero`, theorem
`9d0ed614-19a3-4877-9fea-3e45db13d216`, asserts exactly this: `lastExitShifted` —
which is definitionally `lastNegativeVisit` — is `0` when the path never goes below
zero.)  With that convention the platform's event coincides exactly with the
convention-free last exit event "the path has no negative visit after `t`", so the
statement proved here is the round-9 companion statement
`p2m87ex_last_exit_measurable` written in the platform's own vocabulary.

The measurability is the classical rational-detection argument: the complement of the
last exit event is `{ω | ∃ s > t, X s ω < 0}`, an *uncountable* union of measurable
events, which a σ-algebra does not close under.  Right-continuity repairs it, because a
strictly negative path at a time `s` is strictly negative on a whole right-neighbourhood
of `s`, and that neighbourhood contains a rational time; hence
`{ω | ∃ s > t, X s ω < 0} = {ω | ∃ r ∈ ℚ, t < r ∧ X r ω < 0}`, a *countable* union of
measurable events, whose complement is measurable. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0)
    (hX : HasMeasurableRightContinuousPaths X) :
    MeasurableSet {ω : Ω | lastNegativeVisit X ω ≤ (t : WithTop ℝ≥0)} := by
  have hmeas : ∀ r : ℝ≥0, Measurable (X r) := hX.1
  have hrc : ∀ (s : ℝ≥0) (ω : Ω) (η : ℝ), 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ≥0,
        (s : ℝ) < (u : ℝ) → (u : ℝ) < (s : ℝ) + δ → |X u ω - X s ω| < η :=
    hX.2
  -- (0) the two last-exit events agree: the platform's convention is `sSup ∅ = 0`.
  have hconv : ∀ (ω : Ω),
      (∀ u : ℝ≥0, 0 < u → X u ω < 0 → u ≤ t) ↔
      (∀ s : ℝ≥0, t < s → 0 ≤ X s ω) := by
    intro ω
    have h0t : (0 : ℝ≥0) ≤ t := NNReal.coe_le_coe.mpr (NNReal.coe_nonneg t)
    constructor
    · rintro h s hs
      by_contra hneg
      have hs0 : 0 < s := lt_of_le_of_lt h0t hs
      exact (not_le_of_gt hs) (h s hs0 (lt_of_not_ge hneg))
    · rintro h u hu0 huX
      by_contra hn
      have hut : t < u := lt_of_not_ge hn
      have hnonneg : 0 ≤ X u ω := h u hut
      exact absurd huX (not_lt_of_ge hnonneg)
  have hsupempty : sSup (∅ : Set (WithTop ℝ≥0)) = (⊥ : WithTop ℝ≥0) := by
    have h := WithTop.sSup_eq (s := (∅ : Set (WithTop ℝ≥0))) (by simp)
      (by simpa using (OrderTop.bddAbove (∅ : Set ℝ≥0)))
    rw [h]
    simp
  have hkey : ∀ ω : Ω,
      lastNegativeVisit X ω ≤ (t : WithTop ℝ≥0) ↔
      (∀ u : ℝ≥0, 0 < u → X u ω < 0 → u ≤ t) := by
    intro ω
    set A : Set ℝ≥0 := {u | 0 < u ∧ X u ω < 0} with hAdef
    have hmem : ∀ u : ℝ≥0, u ∈ A ↔ (0 < u ∧ X u ω < 0) := by
      intro u
      rw [hAdef]
      simp
    have hset : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0,
        0 < u ∧ (u : WithTop ℝ≥0) = t ∧ X u ω < 0} = (↑) '' A := by
      ext t
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨u, hu0, hut, hXω⟩
        exact ⟨u, ⟨hu0, hXω⟩, hut⟩
      · rintro ⟨u, ⟨hu0, hXω⟩, hut⟩
        exact ⟨u, hu0, hut, hXω⟩
    have hval : lastNegativeVisit X ω = sSup ((↑) '' A : Set (WithTop ℝ≥0)) := by
      unfold lastNegativeVisit
      rw [hset]
    by_cases hAempty : A = ∅
    · have hSempty : ((↑) '' A : Set (WithTop ℝ≥0)) = ∅ := by
        rw [hAempty, Set.image_empty]
      rw [hval, hSempty, hsupempty]
      constructor
      · intro _
        intro u hu0 huX
        exfalso
        have hmem' : u ∈ A := (hmem u).mpr ⟨hu0, huX⟩
        have hnotmem : u ∉ A := by
          rw [hAempty]
          simp
        exact absurd hmem' hnotmem
      · intro _
        exact bot_le
    · have hAne : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hAempty
      have hSne : ((↑) '' A : Set (WithTop ℝ≥0)).Nonempty := by
        rcases hAne with ⟨u, hu⟩
        exact ⟨(u : WithTop ℝ≥0), ⟨u, hu, rfl⟩⟩
      rw [hval]
      constructor
      · intro h
        have h' : ∀ b ∈ (↑) '' A, b ≤ (t : WithTop ℝ≥0) :=
          (csSup_le_iff (OrderTop.bddAbove _) hSne).mp h
        intro u hu0 huX
        have hmemU : (u : WithTop ℝ≥0) ∈ (↑) '' A :=
          ⟨u, (hmem u).mpr ⟨hu0, huX⟩, rfl⟩
        exact WithTop.coe_le_coe.mp (h' _ hmemU)
      · intro hu
        have h' : ∀ b ∈ (↑) '' A, b ≤ (t : WithTop ℝ≥0) := by
          intro b hb
          rcases hb with ⟨v, hvA, rfl⟩
          have hvA' := (hmem v).mp hvA
          exact WithTop.coe_le_coe.mpr (hu v hvA'.1 hvA'.2)
        exact (csSup_le_iff (OrderTop.bddAbove _) hSne).mpr h'  -- (1) the platform's event is the convention-free last exit event
  have hrw : {ω : Ω | lastNegativeVisit X ω ≤ (t : WithTop ℝ≥0)}
      = {ω : Ω | ∀ s : ℝ≥0, t < s → 0 ≤ X s ω} := by
    ext ω
    exact ((hkey ω).trans (hconv ω))
  rw [hrw]
  -- (2) Right-continuity detects negativity at rational times.
  have hkey2 : ∀ ω : Ω,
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
  -- (3) The rational detection event is a countable union of measurable events.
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
  -- (4) The last exit event is the complement of the rational detection event.
  have hcompl : ({ω : Ω | ∃ r : ℚ, t < qtime r ∧ X (qtime r) ω < 0} : Set Ω).compl
      = {ω : Ω | ∀ s : ℝ≥0, t < s → 0 ≤ X s ω} := by
    ext ω
    constructor
    · intro h
      have hnot : ¬ (∃ r : ℚ, t < qtime r ∧ X (qtime r) ω < 0) := h
      intro s hs
      by_contra hn
      have hneg : X s ω < 0 := lt_of_not_ge hn
      exact hnot ((hkey2 ω).mp ⟨s, hs, hneg⟩)
    · intro h ⟨r, hr1, hr2⟩
      have hnot : ¬ (∃ s : ℝ≥0, t < s ∧ X s ω < 0) := by
        rintro ⟨s, hs, hneg⟩
        exact (not_le_of_gt hneg) (h s hs)
      exact hnot ⟨qtime r, hr1, hr2⟩
  rw [← hcompl]
  exact hneg.compl
