-- Prove2me | solution 1 for Noba2021.Bridges.bandExitClassification
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:55:57.247214+00:00
-- url     : https://prove2.me/submissions/f7b919bd-3387-4e1a-9088-08ba534c2f33

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_27.hex_8b.Thm_Noba2021_Bridges_strictPassageContact
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (a : ℝ) (ha : 0 < a) (h0 : Y 0 ∈ Icc 0 a)
    (hR : ∀ t, ContinuousWithinAt Y (Ici t) t) :
    let U := firstAbove (fun t (_ : Unit) => Y t) a ()
    let D := firstBelow (fun t (_ : Unit) => Y t) 0 ()
    (∀ s : ℝ≥0, (s:WithTop ℝ≥0) < U → (s:WithTop ℝ≥0) < D → Y s ∈ Icc 0 a) ∧
    (∀ s : ℝ≥0, U = (s:WithTop ℝ≥0) → a ≤ Y s) ∧
    (∀ s : ℝ≥0, D = (s:WithTop ℝ≥0) → Y s ≤ 0) ∧
    (U = ⊤ ∧ D = ⊤ ∨
      (∃ s : ℝ≥0, U = (s:WithTop ℝ≥0) ∧ U < D) ∨
      (∃ s : ℝ≥0, D = (s:WithTop ℝ≥0) ∧ D < U)) := by
  dsimp only
  let U := firstAbove (fun t (_ : Unit) => Y t) a ()
  let D := firstBelow (fun t (_ : Unit) => Y t) 0 ()
  change (∀ s : ℝ≥0, (s:WithTop ℝ≥0) < U → (s:WithTop ℝ≥0) < D → Y s ∈ Icc 0 a) ∧
    (∀ s : ℝ≥0, U = (s:WithTop ℝ≥0) → a ≤ Y s) ∧
    (∀ s : ℝ≥0, D = (s:WithTop ℝ≥0) → Y s ≤ 0) ∧
    (U = ⊤ ∧ D = ⊤ ∨
      (∃ s : ℝ≥0, U = (s:WithTop ℝ≥0) ∧ U < D) ∨
      (∃ s : ℝ≥0, D = (s:WithTop ℝ≥0) ∧ D < U))
  have he : firstAbove (fun t (_ : Unit) => -Y t) 0 () = D := by
    unfold D firstAbove firstBelow
    congr 1
    ext t
    simp only [mem_setOf_eq,neg_pos]
  have hu := Noba2021.Bridges.strictPassageContact (fun t (_ : Unit) => Y t) () a hR
  have hd := Noba2021.Bridges.strictPassageContact (fun t (_ : Unit) => -Y t) () 0
    (fun t => (hR t).neg)
  rw [he] at hd
  have hD (s : ℝ≥0) (hs : D = (s:WithTop ℝ≥0)) : Y s ≤ 0 := by
    simpa only [Left.nonneg_neg_iff] using hd.2 s hs
  refine ⟨?_, hu.2, hD, ?_⟩
  · intro s hsU hsD
    rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with hs | hs
    · subst s; exact h0
    · refine ⟨?_,hu.1 s hs hsU⟩
      simpa only [neg_nonpos] using hd.1 s hs hsD
  · have witness (u : WithTop ℝ≥0) (hn : u ≠ ⊤) : ∃ t : ℝ≥0, u = (t:WithTop ℝ≥0) := by
      cases u with
      | top => exact (hn rfl).elim
      | coe t => exact ⟨t,rfl⟩
    rcases lt_trichotomy U D with hl | heq | hg
    · obtain ⟨t,ht⟩ := witness U hl.ne_top
      exact Or.inr (Or.inl ⟨t,ht,hl⟩)
    · by_cases ht : U = ⊤
      · exact Or.inl ⟨ht,heq ▸ ht⟩
      · obtain ⟨_,hh⟩ := witness U ht
        exact False.elim (ha.not_ge ((hu.2 _ hh).trans (hD _ (heq.symm.trans hh))))
    · obtain ⟨t,ht⟩ := witness D hg.ne_top
      exact Or.inr (Or.inr ⟨t,ht,hg⟩)
